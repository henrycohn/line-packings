module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box04.Bounds

/-! # Gram checks for row 5674 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram1_right.bind (run row5674Orientation.signs 1 0x8194))).map Grid.toRows)
private def box5674_4_gram55_run0 : Option (Grid 12) := box5674_4_gram55_run0Rows.map Grid.ofRows
private theorem box5674_4_gram55_run0_eq : (box5674_4_gram1_right.bind (run row5674Orientation.signs 1 0x8194)) = box5674_4_gram55_run0 := by decide +kernel

private theorem box5674_4_gram55_run : box5674_4_gram1_right.bind (run row5674Orientation.signs 1 0x8194) = box5674_4_gram55_run0 :=
  box5674_4_gram55_run0_eq

private def box5674_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram55_run0 0 0 3 9 (-101260464675105) false).map Grid.toRows)
private def box5674_4_gram55_left : Option (Grid 12) := box5674_4_gram55_leftRows.map Grid.ofRows
private theorem box5674_4_gram55_left_eq : splitChild? row5674Orientation.signs box5674_4_gram55_run0 0 0 3 9 (-101260464675105) false = box5674_4_gram55_left := by decide +kernel

private def box5674_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram55_run0 0 0 3 9 (-101260464675105) true).map Grid.toRows)
private def box5674_4_gram55_right : Option (Grid 12) := box5674_4_gram55_rightRows.map Grid.ofRows
private theorem box5674_4_gram55_right_eq : splitChild? row5674Orientation.signs box5674_4_gram55_run0 0 0 3 9 (-101260464675105) true = box5674_4_gram55_right := by decide +kernel

private def box5674_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram55_left.bind (run row5674Orientation.signs 8 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b0629321213032103296409190319321213032103296b293932121303210329691329321213032103296932121303296439193219132))).map Grid.toRows)
private def box5674_4_gram56_run0 : Option (Grid 12) := box5674_4_gram56_run0Rows.map Grid.ofRows
private theorem box5674_4_gram56_run0_eq : (box5674_4_gram55_left.bind (run row5674Orientation.signs 8 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b0629321213032103296409190319321213032103296b293932121303210329691329321213032103296932121303296439193219132)) = box5674_4_gram56_run0 := by decide +kernel

private def box5674_4_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram56_run0.bind (run row5674Orientation.signs 8 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b0629321213032103296409190319321213032103296b2939321213032103296913293212130))).map Grid.toRows)
private def box5674_4_gram56_run8 : Option (Grid 12) := box5674_4_gram56_run8Rows.map Grid.ofRows
private theorem box5674_4_gram56_run8_eq : (box5674_4_gram56_run0.bind (run row5674Orientation.signs 8 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b0629321213032103296409190319321213032103296b2939321213032103296913293212130)) = box5674_4_gram56_run8 := by decide +kernel

private def box5674_4_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram56_run8.bind (run row5674Orientation.signs 8 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b0629321213032103296409190319321213032103296))).map Grid.toRows)
private def box5674_4_gram56_run16 : Option (Grid 12) := box5674_4_gram56_run16Rows.map Grid.ofRows
private theorem box5674_4_gram56_run16_eq : (box5674_4_gram56_run8.bind (run row5674Orientation.signs 8 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b0629321213032103296409190319321213032103296)) = box5674_4_gram56_run16 := by decide +kernel

private def box5674_4_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram56_run16.bind (run row5674Orientation.signs 8 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b06293212130))).map Grid.toRows)
private def box5674_4_gram56_run24 : Option (Grid 12) := box5674_4_gram56_run24Rows.map Grid.ofRows
private theorem box5674_4_gram56_run24_eq : (box5674_4_gram56_run16.bind (run row5674Orientation.signs 8 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b06293212130)) = box5674_4_gram56_run24 := by decide +kernel

private def box5674_4_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram56_run24.bind (run row5674Orientation.signs 8 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132))).map Grid.toRows)
private def box5674_4_gram56_run32 : Option (Grid 12) := box5674_4_gram56_run32Rows.map Grid.ofRows
private theorem box5674_4_gram56_run32_eq : (box5674_4_gram56_run24.bind (run row5674Orientation.signs 8 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132)) = box5674_4_gram56_run32 := by decide +kernel

private def box5674_4_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram56_run32.bind (run row5674Orientation.signs 7 0x1093904140b3b0624391b291b031))).map Grid.toRows)
private def box5674_4_gram56_run40 : Option (Grid 12) := box5674_4_gram56_run40Rows.map Grid.ofRows
private theorem box5674_4_gram56_run40_eq : (box5674_4_gram56_run32.bind (run row5674Orientation.signs 7 0x1093904140b3b0624391b291b031)) = box5674_4_gram56_run40 := by decide +kernel

private theorem box5674_4_gram56_run : box5674_4_gram55_left.bind (run row5674Orientation.signs 47 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b0629321213032103296409190319321213032103296b293932121303210329691329321213032103296932121303296439193219132) = box5674_4_gram56_run40 :=
  run_from_eq row5674Orientation.signs 8 39 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b0629321213032103296409190319321213032103296b293932121303210329691329321213032103296932121303296439193219132 box5674_4_gram56_run0_eq (run_from_eq row5674Orientation.signs 8 31 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b0629321213032103296409190319321213032103296b2939321213032103296913293212130 box5674_4_gram56_run8_eq (run_from_eq row5674Orientation.signs 8 23 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b0629321213032103296409190319321213032103296 box5674_4_gram56_run16_eq (run_from_eq row5674Orientation.signs 8 15 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b06293212130 box5674_4_gram56_run24_eq (run_from_eq row5674Orientation.signs 8 7 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132 box5674_4_gram56_run32_eq (box5674_4_gram56_run40_eq)))))

def box5674_4_gram56 : Tree 12 := .close 47 0x1093904140b3b0624391b291b031b396b194b0944091b9319031b1629132b430213032103296b293b0629321213032103296409190319321213032103296b293932121303210329691329321213032103296932121303296439193219132
private theorem box5674_4_gram56_checked : box5674_4_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram56_run (by decide +kernel)

private def box5674_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram55_right.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b293987392639362b0629062b9326032409192612130321090639362916290326032902121303296b293))).map Grid.toRows)
private def box5674_4_gram57_run0 : Option (Grid 12) := box5674_4_gram57_run0Rows.map Grid.ofRows
private theorem box5674_4_gram57_run0_eq : (box5674_4_gram55_right.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b293987392639362b0629062b9326032409192612130321090639362916290326032902121303296b293)) = box5674_4_gram57_run0 := by decide +kernel

private def box5674_4_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram57_run0.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b293987392639362b0629062b932603240919261213032109063))).map Grid.toRows)
private def box5674_4_gram57_run8 : Option (Grid 12) := box5674_4_gram57_run8Rows.map Grid.ofRows
private theorem box5674_4_gram57_run8_eq : (box5674_4_gram57_run0.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b293987392639362b0629062b932603240919261213032109063)) = box5674_4_gram57_run8 := by decide +kernel

private def box5674_4_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram57_run8.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b293987392639362b062))).map Grid.toRows)
private def box5674_4_gram57_run16 : Option (Grid 12) := box5674_4_gram57_run16Rows.map Grid.ofRows
private theorem box5674_4_gram57_run16_eq : (box5674_4_gram57_run8.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b293987392639362b062)) = box5674_4_gram57_run16 := by decide +kernel

private def box5674_4_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram57_run16.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b470))).map Grid.toRows)
private def box5674_4_gram57_run24 : Option (Grid 12) := box5674_4_gram57_run24Rows.map Grid.ofRows
private theorem box5674_4_gram57_run24_eq : (box5674_4_gram57_run16.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b470)) = box5674_4_gram57_run24 := by decide +kernel

private def box5674_4_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram57_run24.bind (run row5674Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5674_4_gram57_run32 : Option (Grid 12) := box5674_4_gram57_run32Rows.map Grid.ofRows
private theorem box5674_4_gram57_run32_eq : (box5674_4_gram57_run24.bind (run row5674Orientation.signs 1 0xb184)) = box5674_4_gram57_run32 := by decide +kernel

private theorem box5674_4_gram57_run : box5674_4_gram55_right.bind (run row5674Orientation.signs 33 0xb1848192b16291626132829182414290b47021303210b793b293987392639362b0629062b9326032409192612130321090639362916290326032902121303296b293) = box5674_4_gram57_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0xb1848192b16291626132829182414290b47021303210b793b293987392639362b0629062b9326032409192612130321090639362916290326032902121303296b293 box5674_4_gram57_run0_eq (run_from_eq row5674Orientation.signs 8 17 0xb1848192b16291626132829182414290b47021303210b793b293987392639362b0629062b932603240919261213032109063 box5674_4_gram57_run8_eq (run_from_eq row5674Orientation.signs 8 9 0xb1848192b16291626132829182414290b47021303210b793b293987392639362b062 box5674_4_gram57_run16_eq (run_from_eq row5674Orientation.signs 8 1 0xb1848192b16291626132829182414290b470 box5674_4_gram57_run24_eq (box5674_4_gram57_run32_eq))))

def box5674_4_gram57 : Tree 12 := .close 33 0xb1848192b16291626132829182414290b47021303210b793b293987392639362b0629062b9326032409192612130321090639362916290326032902121303296b293
private theorem box5674_4_gram57_checked : box5674_4_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram57_run (by decide +kernel)

def box5674_4_gram55 : Tree 12 := .split 1 0x8194 3 9 (-101260464675105) box5674_4_gram56 box5674_4_gram57
theorem box5674_4_gram55_checked : box5674_4_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram55_run box5674_4_gram55_left_eq box5674_4_gram55_right_eq box5674_4_gram56_checked box5674_4_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
