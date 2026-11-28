module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.Bounds

/-! # Gram checks for row 5674 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram66_right.bind (run row5674Orientation.signs 8 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321021303210329693212130321032969162932121303210329691629321213032969321916221308194))).map Grid.toRows)
private def box5674_5_gram112_run0 : Option (Grid 12) := box5674_5_gram112_run0Rows.map Grid.ofRows
private theorem box5674_5_gram112_run0_eq : (box5674_5_gram66_right.bind (run row5674Orientation.signs 8 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321021303210329693212130321032969162932121303210329691629321213032969321916221308194)) = box5674_5_gram112_run0 := by decide +kernel

private def box5674_5_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram112_run0.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210213032103296932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_5_gram112_run8 : Option (Grid 12) := box5674_5_gram112_run8Rows.map Grid.ofRows
private theorem box5674_5_gram112_run8_eq : (box5674_5_gram112_run0.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210213032103296932121303210329691629321213032103296)) = box5674_5_gram112_run8 := by decide +kernel

private def box5674_5_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram112_run8.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210329691629321213032102130321032969321))).map Grid.toRows)
private def box5674_5_gram112_run16 : Option (Grid 12) := box5674_5_gram112_run16Rows.map Grid.ofRows
private theorem box5674_5_gram112_run16_eq : (box5674_5_gram112_run8.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210329691629321213032102130321032969321)) = box5674_5_gram112_run16 := by decide +kernel

private def box5674_5_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram112_run16.bind (run row5674Orientation.signs 8 0x3296916293212130321032969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_5_gram112_run24 : Option (Grid 12) := box5674_5_gram112_run24Rows.map Grid.ofRows
private theorem box5674_5_gram112_run24_eq : (box5674_5_gram112_run16.bind (run row5674Orientation.signs 8 0x3296916293212130321032969162932121303210329691629321213032103296)) = box5674_5_gram112_run24 := by decide +kernel

private def box5674_5_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram112_run24.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321))).map Grid.toRows)
private def box5674_5_gram112_run32 : Option (Grid 12) := box5674_5_gram112_run32Rows.map Grid.ofRows
private theorem box5674_5_gram112_run32_eq : (box5674_5_gram112_run24.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321)) = box5674_5_gram112_run32 := by decide +kernel

private theorem box5674_5_gram112_run : box5674_5_gram66_right.bind (run row5674Orientation.signs 40 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321021303210329693212130321032969162932121303210329691629321213032969321916221308194) = box5674_5_gram112_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321021303210329693212130321032969162932121303210329691629321213032969321916221308194 box5674_5_gram112_run0_eq (run_from_eq row5674Orientation.signs 8 24 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210213032103296932121303210329691629321213032103296 box5674_5_gram112_run8_eq (run_from_eq row5674Orientation.signs 8 16 0x329691629321213032103296916293212130321032969162932121303210329691629321213032102130321032969321 box5674_5_gram112_run16_eq (run_from_eq row5674Orientation.signs 8 8 0x3296916293212130321032969162932121303210329691629321213032103296 box5674_5_gram112_run24_eq (box5674_5_gram112_run32_eq))))

private def box5674_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram112_run32 0 0 7 9 (-65738790323292) false).map Grid.toRows)
private def box5674_5_gram112_left : Option (Grid 12) := box5674_5_gram112_leftRows.map Grid.ofRows
private theorem box5674_5_gram112_left_eq : splitChild? row5674Orientation.signs box5674_5_gram112_run32 0 0 7 9 (-65738790323292) false = box5674_5_gram112_left := by decide +kernel

private def box5674_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram112_run32 0 0 7 9 (-65738790323292) true).map Grid.toRows)
private def box5674_5_gram112_right : Option (Grid 12) := box5674_5_gram112_rightRows.map Grid.ofRows
private theorem box5674_5_gram112_right_eq : splitChild? row5674Orientation.signs box5674_5_gram112_run32 0 0 7 9 (-65738790323292) true = box5674_5_gram112_right := by decide +kernel

private def box5674_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram112_left.bind (run row5674Orientation.signs 8 0x329691629321213032103296932121303210))).map Grid.toRows)
private def box5674_5_gram113_run0 : Option (Grid 12) := box5674_5_gram113_run0Rows.map Grid.ofRows
private theorem box5674_5_gram113_run0_eq : (box5674_5_gram112_left.bind (run row5674Orientation.signs 8 0x329691629321213032103296932121303210)) = box5674_5_gram113_run0 := by decide +kernel

private def box5674_5_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram113_run0.bind (run row5674Orientation.signs 1 0x3296))).map Grid.toRows)
private def box5674_5_gram113_run8 : Option (Grid 12) := box5674_5_gram113_run8Rows.map Grid.ofRows
private theorem box5674_5_gram113_run8_eq : (box5674_5_gram113_run0.bind (run row5674Orientation.signs 1 0x3296)) = box5674_5_gram113_run8 := by decide +kernel

private theorem box5674_5_gram113_run : box5674_5_gram112_left.bind (run row5674Orientation.signs 9 0x329691629321213032103296932121303210) = box5674_5_gram113_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x329691629321213032103296932121303210 box5674_5_gram113_run0_eq (box5674_5_gram113_run8_eq)

private def box5674_5_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram113_run8 0 0 3 9 (-98914739961812) false).map Grid.toRows)
private def box5674_5_gram113_left : Option (Grid 12) := box5674_5_gram113_leftRows.map Grid.ofRows
private theorem box5674_5_gram113_left_eq : splitChild? row5674Orientation.signs box5674_5_gram113_run8 0 0 3 9 (-98914739961812) false = box5674_5_gram113_left := by decide +kernel

private def box5674_5_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram113_run8 0 0 3 9 (-98914739961812) true).map Grid.toRows)
private def box5674_5_gram113_right : Option (Grid 12) := box5674_5_gram113_rightRows.map Grid.ofRows
private theorem box5674_5_gram113_right_eq : splitChild? row5674Orientation.signs box5674_5_gram113_run8 0 0 3 9 (-98914739961812) true = box5674_5_gram113_right := by decide +kernel

private def box5674_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram113_left.bind (run row5674Orientation.signs 8 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b43021303210b3963296b29371939173b162b062b93260324391409190319321213032103296b29371939173932121303210))).map Grid.toRows)
private def box5674_5_gram114_run0 : Option (Grid 12) := box5674_5_gram114_run0Rows.map Grid.ofRows
private theorem box5674_5_gram114_run0_eq : (box5674_5_gram113_left.bind (run row5674Orientation.signs 8 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b43021303210b3963296b29371939173b162b062b93260324391409190319321213032103296b29371939173932121303210)) = box5674_5_gram114_run0 := by decide +kernel

private def box5674_5_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram114_run0.bind (run row5674Orientation.signs 8 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b43021303210b3963296b29371939173b162b062b932603243914091903193212130))).map Grid.toRows)
private def box5674_5_gram114_run8 : Option (Grid 12) := box5674_5_gram114_run8Rows.map Grid.ofRows
private theorem box5674_5_gram114_run8_eq : (box5674_5_gram114_run0.bind (run row5674Orientation.signs 8 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b43021303210b3963296b29371939173b162b062b932603243914091903193212130)) = box5674_5_gram114_run8 := by decide +kernel

private def box5674_5_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram114_run8.bind (run row5674Orientation.signs 8 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b43021303210b3963296b29371939173b162))).map Grid.toRows)
private def box5674_5_gram114_run16 : Option (Grid 12) := box5674_5_gram114_run16Rows.map Grid.ofRows
private theorem box5674_5_gram114_run16_eq : (box5674_5_gram114_run8.bind (run row5674Orientation.signs 8 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b43021303210b3963296b29371939173b162)) = box5674_5_gram114_run16 := by decide +kernel

private def box5674_5_gram114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram114_run16.bind (run row5674Orientation.signs 8 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b430))).map Grid.toRows)
private def box5674_5_gram114_run24 : Option (Grid 12) := box5674_5_gram114_run24Rows.map Grid.ofRows
private theorem box5674_5_gram114_run24_eq : (box5674_5_gram114_run16.bind (run row5674Orientation.signs 8 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b430)) = box5674_5_gram114_run24 := by decide +kernel

private def box5674_5_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram114_run24.bind (run row5674Orientation.signs 8 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b396))).map Grid.toRows)
private def box5674_5_gram114_run32 : Option (Grid 12) := box5674_5_gram114_run32Rows.map Grid.ofRows
private theorem box5674_5_gram114_run32_eq : (box5674_5_gram114_run24.bind (run row5674Orientation.signs 8 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b396)) = box5674_5_gram114_run32 := by decide +kernel

private def box5674_5_gram114_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram114_run32.bind (run row5674Orientation.signs 8 0xb194b162b291b941b430b194b094b162b062b9324391b291))).map Grid.toRows)
private def box5674_5_gram114_run40 : Option (Grid 12) := box5674_5_gram114_run40Rows.map Grid.ofRows
private theorem box5674_5_gram114_run40_eq : (box5674_5_gram114_run32.bind (run row5674Orientation.signs 8 0xb194b162b291b941b430b194b094b162b062b9324391b291)) = box5674_5_gram114_run40 := by decide +kernel

private def box5674_5_gram114_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram114_run40.bind (run row5674Orientation.signs 4 0xb194b162b291b941))).map Grid.toRows)
private def box5674_5_gram114_run48 : Option (Grid 12) := box5674_5_gram114_run48Rows.map Grid.ofRows
private theorem box5674_5_gram114_run48_eq : (box5674_5_gram114_run40.bind (run row5674Orientation.signs 4 0xb194b162b291b941)) = box5674_5_gram114_run48 := by decide +kernel

private theorem box5674_5_gram114_run : box5674_5_gram113_left.bind (run row5674Orientation.signs 52 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b43021303210b3963296b29371939173b162b062b93260324391409190319321213032103296b29371939173932121303210) = box5674_5_gram114_run48 :=
  run_from_eq row5674Orientation.signs 8 44 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b43021303210b3963296b29371939173b162b062b93260324391409190319321213032103296b29371939173932121303210 box5674_5_gram114_run0_eq (run_from_eq row5674Orientation.signs 8 36 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b43021303210b3963296b29371939173b162b062b932603243914091903193212130 box5674_5_gram114_run8_eq (run_from_eq row5674Orientation.signs 8 28 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b43021303210b3963296b29371939173b162 box5674_5_gram114_run16_eq (run_from_eq row5674Orientation.signs 8 20 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b430 box5674_5_gram114_run24_eq (run_from_eq row5674Orientation.signs 8 12 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b396 box5674_5_gram114_run32_eq (run_from_eq row5674Orientation.signs 8 4 0xb194b162b291b941b430b194b094b162b062b9324391b291 box5674_5_gram114_run40_eq (box5674_5_gram114_run48_eq))))))

def box5674_5_gram114 : Tree 12 := .close 52 0xb194b162b291b941b430b194b094b162b062b9324391b2914091926190319321b43021303210b3963296b1949173b062b93240919321b43021303210b3963296b29371939173b162b062b93260324391409190319321213032103296b29371939173932121303210
private theorem box5674_5_gram114_checked : box5674_5_gram114.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram113_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram114_run (by decide +kernel)

private def box5674_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram113_right.bind (run row5674Orientation.signs 8 0x72a5a295a293729393629261759021303210a39795b690625062b9329032603292619021213032103296))).map Grid.toRows)
private def box5674_5_gram115_run0 : Option (Grid 12) := box5674_5_gram115_run0Rows.map Grid.ofRows
private theorem box5674_5_gram115_run0_eq : (box5674_5_gram113_right.bind (run row5674Orientation.signs 8 0x72a5a295a293729393629261759021303210a39795b690625062b9329032603292619021213032103296)) = box5674_5_gram115_run0 := by decide +kernel

private def box5674_5_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram115_run0.bind (run row5674Orientation.signs 8 0x72a5a295a293729393629261759021303210a39795b690625062))).map Grid.toRows)
private def box5674_5_gram115_run8 : Option (Grid 12) := box5674_5_gram115_run8Rows.map Grid.ofRows
private theorem box5674_5_gram115_run8_eq : (box5674_5_gram115_run0.bind (run row5674Orientation.signs 8 0x72a5a295a293729393629261759021303210a39795b690625062)) = box5674_5_gram115_run8 := by decide +kernel

private def box5674_5_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram115_run8.bind (run row5674Orientation.signs 5 0x72a5a295a29372939362))).map Grid.toRows)
private def box5674_5_gram115_run16 : Option (Grid 12) := box5674_5_gram115_run16Rows.map Grid.ofRows
private theorem box5674_5_gram115_run16_eq : (box5674_5_gram115_run8.bind (run row5674Orientation.signs 5 0x72a5a295a29372939362)) = box5674_5_gram115_run16 := by decide +kernel

private theorem box5674_5_gram115_run : box5674_5_gram113_right.bind (run row5674Orientation.signs 21 0x72a5a295a293729393629261759021303210a39795b690625062b9329032603292619021213032103296) = box5674_5_gram115_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x72a5a295a293729393629261759021303210a39795b690625062b9329032603292619021213032103296 box5674_5_gram115_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x72a5a295a293729393629261759021303210a39795b690625062 box5674_5_gram115_run8_eq (box5674_5_gram115_run16_eq))

def box5674_5_gram115 : Tree 12 := .close 21 0x72a5a295a293729393629261759021303210a39795b690625062b9329032603292619021213032103296
private theorem box5674_5_gram115_checked : box5674_5_gram115.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram113_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram115_run (by decide +kernel)

def box5674_5_gram113 : Tree 12 := .split 9 0x329691629321213032103296932121303210 3 9 (-98914739961812) box5674_5_gram114 box5674_5_gram115
private theorem box5674_5_gram113_checked : box5674_5_gram113.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram112_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram113_run box5674_5_gram113_left_eq box5674_5_gram113_right_eq box5674_5_gram114_checked box5674_5_gram115_checked

private def box5674_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram112_right.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_5_gram116_run0 : Option (Grid 12) := box5674_5_gram116_run0Rows.map Grid.ofRows
private theorem box5674_5_gram116_run0_eq : (box5674_5_gram112_right.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210)) = box5674_5_gram116_run0 := by decide +kernel

private def box5674_5_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram116_run0.bind (run row5674Orientation.signs 8 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_5_gram116_run8 : Option (Grid 12) := box5674_5_gram116_run8Rows.map Grid.ofRows
private theorem box5674_5_gram116_run8_eq : (box5674_5_gram116_run0.bind (run row5674Orientation.signs 8 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162)) = box5674_5_gram116_run8 := by decide +kernel

private def box5674_5_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram116_run8.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_5_gram116_run16 : Option (Grid 12) := box5674_5_gram116_run16Rows.map Grid.ofRows
private theorem box5674_5_gram116_run16_eq : (box5674_5_gram116_run8.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130)) = box5674_5_gram116_run16 := by decide +kernel

private def box5674_5_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram116_run16.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_5_gram116_run24 : Option (Grid 12) := box5674_5_gram116_run24Rows.map Grid.ofRows
private theorem box5674_5_gram116_run24_eq : (box5674_5_gram116_run16.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296)) = box5674_5_gram116_run24 := by decide +kernel

private def box5674_5_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram116_run24.bind (run row5674Orientation.signs 8 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321))).map Grid.toRows)
private def box5674_5_gram116_run32 : Option (Grid 12) := box5674_5_gram116_run32Rows.map Grid.ofRows
private theorem box5674_5_gram116_run32_eq : (box5674_5_gram116_run24.bind (run row5674Orientation.signs 8 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321)) = box5674_5_gram116_run32 := by decide +kernel

private def box5674_5_gram116_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram116_run32.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_5_gram116_run40 : Option (Grid 12) := box5674_5_gram116_run40Rows.map Grid.ofRows
private theorem box5674_5_gram116_run40_eq : (box5674_5_gram116_run32.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210)) = box5674_5_gram116_run40 := by decide +kernel

private def box5674_5_gram116_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram116_run40.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_5_gram116_run48 : Option (Grid 12) := box5674_5_gram116_run48Rows.map Grid.ofRows
private theorem box5674_5_gram116_run48_eq : (box5674_5_gram116_run40.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162)) = box5674_5_gram116_run48 := by decide +kernel

private def box5674_5_gram116_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram116_run48.bind (run row5674Orientation.signs 4 0x3296916293212130))).map Grid.toRows)
private def box5674_5_gram116_run56 : Option (Grid 12) := box5674_5_gram116_run56Rows.map Grid.ofRows
private theorem box5674_5_gram116_run56_eq : (box5674_5_gram116_run48.bind (run row5674Orientation.signs 4 0x3296916293212130)) = box5674_5_gram116_run56 := by decide +kernel

private theorem box5674_5_gram116_run : box5674_5_gram112_right.bind (run row5674Orientation.signs 60 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210) = box5674_5_gram116_run56 :=
  run_from_eq row5674Orientation.signs 8 52 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 box5674_5_gram116_run0_eq (run_from_eq row5674Orientation.signs 8 44 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162 box5674_5_gram116_run8_eq (run_from_eq row5674Orientation.signs 8 36 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130 box5674_5_gram116_run16_eq (run_from_eq row5674Orientation.signs 8 28 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296 box5674_5_gram116_run24_eq (run_from_eq row5674Orientation.signs 8 20 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321 box5674_5_gram116_run32_eq (run_from_eq row5674Orientation.signs 8 12 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210 box5674_5_gram116_run40_eq (run_from_eq row5674Orientation.signs 8 4 0x329691629321213032103296916293212130321032969162 box5674_5_gram116_run48_eq (box5674_5_gram116_run56_eq)))))))

private def box5674_5_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram116_run56 0 0 3 9 (-98914739961812) false).map Grid.toRows)
private def box5674_5_gram116_left : Option (Grid 12) := box5674_5_gram116_leftRows.map Grid.ofRows
private theorem box5674_5_gram116_left_eq : splitChild? row5674Orientation.signs box5674_5_gram116_run56 0 0 3 9 (-98914739961812) false = box5674_5_gram116_left := by decide +kernel

private def box5674_5_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram116_run56 0 0 3 9 (-98914739961812) true).map Grid.toRows)
private def box5674_5_gram116_right : Option (Grid 12) := box5674_5_gram116_rightRows.map Grid.ofRows
private theorem box5674_5_gram116_right_eq : splitChild? row5674Orientation.signs box5674_5_gram116_run56 0 0 3 9 (-98914739961812) true = box5674_5_gram116_right := by decide +kernel

private def box5674_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram116_left.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b2937193932174902130321074b8b796b496329676936492b932429140919031932142902130421032103296b29391734091903193212130321032969173932121303210))).map Grid.toRows)
private def box5674_5_gram117_run0 : Option (Grid 12) := box5674_5_gram117_run0Rows.map Grid.ofRows
private theorem box5674_5_gram117_run0_eq : (box5674_5_gram116_left.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b2937193932174902130321074b8b796b496329676936492b932429140919031932142902130421032103296b29391734091903193212130321032969173932121303210)) = box5674_5_gram117_run0 := by decide +kernel

private def box5674_5_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram117_run0.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b2937193932174902130321074b8b796b496329676936492b932429140919031932142902130421032103296b293917340919031))).map Grid.toRows)
private def box5674_5_gram117_run8 : Option (Grid 12) := box5674_5_gram117_run8Rows.map Grid.ofRows
private theorem box5674_5_gram117_run8_eq : (box5674_5_gram117_run0.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b2937193932174902130321074b8b796b496329676936492b932429140919031932142902130421032103296b293917340919031)) = box5674_5_gram117_run8 := by decide +kernel

private def box5674_5_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram117_run8.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b2937193932174902130321074b8b796b496329676936492b93242914091903193214290))).map Grid.toRows)
private def box5674_5_gram117_run16 : Option (Grid 12) := box5674_5_gram117_run16Rows.map Grid.ofRows
private theorem box5674_5_gram117_run16_eq : (box5674_5_gram117_run8.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b2937193932174902130321074b8b796b496329676936492b93242914091903193214290)) = box5674_5_gram117_run16 := by decide +kernel

private def box5674_5_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram117_run16.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b2937193932174902130321074b8b796b4963296))).map Grid.toRows)
private def box5674_5_gram117_run24 : Option (Grid 12) := box5674_5_gram117_run24Rows.map Grid.ofRows
private theorem box5674_5_gram117_run24_eq : (box5674_5_gram117_run16.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b2937193932174902130321074b8b796b4963296)) = box5674_5_gram117_run24 := by decide +kernel

private def box5674_5_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram117_run24.bind (run row5674Orientation.signs 7 0x321021b63296b1848174b2937193))).map Grid.toRows)
private def box5674_5_gram117_run32 : Option (Grid 12) := box5674_5_gram117_run32Rows.map Grid.ofRows
private theorem box5674_5_gram117_run32_eq : (box5674_5_gram117_run24.bind (run row5674Orientation.signs 7 0x321021b63296b1848174b2937193)) = box5674_5_gram117_run32 := by decide +kernel

private theorem box5674_5_gram117_run : box5674_5_gram116_left.bind (run row5674Orientation.signs 39 0x321021b63296b1848174b2937193932174902130321074b8b796b496329676936492b932429140919031932142902130421032103296b29391734091903193212130321032969173932121303210) = box5674_5_gram117_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0x321021b63296b1848174b2937193932174902130321074b8b796b496329676936492b932429140919031932142902130421032103296b29391734091903193212130321032969173932121303210 box5674_5_gram117_run0_eq (run_from_eq row5674Orientation.signs 8 23 0x321021b63296b1848174b2937193932174902130321074b8b796b496329676936492b932429140919031932142902130421032103296b293917340919031 box5674_5_gram117_run8_eq (run_from_eq row5674Orientation.signs 8 15 0x321021b63296b1848174b2937193932174902130321074b8b796b496329676936492b93242914091903193214290 box5674_5_gram117_run16_eq (run_from_eq row5674Orientation.signs 8 7 0x321021b63296b1848174b2937193932174902130321074b8b796b4963296 box5674_5_gram117_run24_eq (box5674_5_gram117_run32_eq))))

def box5674_5_gram117 : Tree 12 := .close 39 0x321021b63296b1848174b2937193932174902130321074b8b796b496329676936492b932429140919031932142902130421032103296b29391734091903193212130321032969173932121303210
private theorem box5674_5_gram117_checked : box5674_5_gram117.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram116_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram117_run (by decide +kernel)

private def box5674_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram116_right.bind (run row5674Orientation.signs 8 0x652165b0213051203210509795b651b690639362b162b0625062b932613260329261652175902130652051203210509795b6b2939063936291625062b932903260329261902121303296))).map Grid.toRows)
private def box5674_5_gram118_run0 : Option (Grid 12) := box5674_5_gram118_run0Rows.map Grid.ofRows
private theorem box5674_5_gram118_run0_eq : (box5674_5_gram116_right.bind (run row5674Orientation.signs 8 0x652165b0213051203210509795b651b690639362b162b0625062b932613260329261652175902130652051203210509795b6b2939063936291625062b932903260329261902121303296)) = box5674_5_gram118_run0 := by decide +kernel

private def box5674_5_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram118_run0.bind (run row5674Orientation.signs 8 0x652165b0213051203210509795b651b690639362b162b0625062b932613260329261652175902130652051203210509795b6b293906393629162))).map Grid.toRows)
private def box5674_5_gram118_run8 : Option (Grid 12) := box5674_5_gram118_run8Rows.map Grid.ofRows
private theorem box5674_5_gram118_run8_eq : (box5674_5_gram118_run0.bind (run row5674Orientation.signs 8 0x652165b0213051203210509795b651b690639362b162b0625062b932613260329261652175902130652051203210509795b6b293906393629162)) = box5674_5_gram118_run8 := by decide +kernel

private def box5674_5_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram118_run8.bind (run row5674Orientation.signs 8 0x652165b0213051203210509795b651b690639362b162b0625062b9326132603292616521759021306520))).map Grid.toRows)
private def box5674_5_gram118_run16 : Option (Grid 12) := box5674_5_gram118_run16Rows.map Grid.ofRows
private theorem box5674_5_gram118_run16_eq : (box5674_5_gram118_run8.bind (run row5674Orientation.signs 8 0x652165b0213051203210509795b651b690639362b162b0625062b9326132603292616521759021306520)) = box5674_5_gram118_run16 := by decide +kernel

private def box5674_5_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram118_run16.bind (run row5674Orientation.signs 8 0x652165b0213051203210509795b651b690639362b162b0625062))).map Grid.toRows)
private def box5674_5_gram118_run24 : Option (Grid 12) := box5674_5_gram118_run24Rows.map Grid.ofRows
private theorem box5674_5_gram118_run24_eq : (box5674_5_gram118_run16.bind (run row5674Orientation.signs 8 0x652165b0213051203210509795b651b690639362b162b0625062)) = box5674_5_gram118_run24 := by decide +kernel

private def box5674_5_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram118_run24.bind (run row5674Orientation.signs 5 0x652165b0213051203210))).map Grid.toRows)
private def box5674_5_gram118_run32 : Option (Grid 12) := box5674_5_gram118_run32Rows.map Grid.ofRows
private theorem box5674_5_gram118_run32_eq : (box5674_5_gram118_run24.bind (run row5674Orientation.signs 5 0x652165b0213051203210)) = box5674_5_gram118_run32 := by decide +kernel

private theorem box5674_5_gram118_run : box5674_5_gram116_right.bind (run row5674Orientation.signs 37 0x652165b0213051203210509795b651b690639362b162b0625062b932613260329261652175902130652051203210509795b6b2939063936291625062b932903260329261902121303296) = box5674_5_gram118_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0x652165b0213051203210509795b651b690639362b162b0625062b932613260329261652175902130652051203210509795b6b2939063936291625062b932903260329261902121303296 box5674_5_gram118_run0_eq (run_from_eq row5674Orientation.signs 8 21 0x652165b0213051203210509795b651b690639362b162b0625062b932613260329261652175902130652051203210509795b6b293906393629162 box5674_5_gram118_run8_eq (run_from_eq row5674Orientation.signs 8 13 0x652165b0213051203210509795b651b690639362b162b0625062b9326132603292616521759021306520 box5674_5_gram118_run16_eq (run_from_eq row5674Orientation.signs 8 5 0x652165b0213051203210509795b651b690639362b162b0625062 box5674_5_gram118_run24_eq (box5674_5_gram118_run32_eq))))

def box5674_5_gram118 : Tree 12 := .close 37 0x652165b0213051203210509795b651b690639362b162b0625062b932613260329261652175902130652051203210509795b6b2939063936291625062b932903260329261902121303296
private theorem box5674_5_gram118_checked : box5674_5_gram118.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram116_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram118_run (by decide +kernel)

def box5674_5_gram116 : Tree 12 := .split 60 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 3 9 (-98914739961812) box5674_5_gram117 box5674_5_gram118
private theorem box5674_5_gram116_checked : box5674_5_gram116.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram112_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram116_run box5674_5_gram116_left_eq box5674_5_gram116_right_eq box5674_5_gram117_checked box5674_5_gram118_checked

def box5674_5_gram112 : Tree 12 := .split 40 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321021303210329693212130321032969162932121303210329691629321213032969321916221308194 7 9 (-65738790323292) box5674_5_gram113 box5674_5_gram116
theorem box5674_5_gram112_checked : box5674_5_gram112.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram66_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram112_run box5674_5_gram112_left_eq box5674_5_gram112_right_eq box5674_5_gram113_checked box5674_5_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
