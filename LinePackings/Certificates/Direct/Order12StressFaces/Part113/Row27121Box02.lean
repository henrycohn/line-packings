module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27121_2_start : Option (Grid 12) := box27121_2_startRows.map Grid.ofRows
private theorem box27121_2_start_eq : (some (angleStart row27121Pattern row27121Cuts (204526754952379, 204896190859312))) = box27121_2_start := by decide +kernel

private def box27121_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_start.bind (run row27121Orientation.signs 12 0xa2b742b663b4a153a053b043a04385918491938190418531))).map Grid.toRows)
private def box27121_2_gram0_run0 : Option (Grid 12) := box27121_2_gram0_run0Rows.map Grid.ofRows
private theorem box27121_2_gram0_run0_eq : (box27121_2_start.bind (run row27121Orientation.signs 12 0xa2b742b663b4a153a053b043a04385918491938190418531)) = box27121_2_gram0_run0 := by decide +kernel

private theorem box27121_2_gram0_run : box27121_2_start.bind (run row27121Orientation.signs 12 0xa2b742b663b4a153a053b043a04385918491938190418531) = box27121_2_gram0_run0 :=
  box27121_2_gram0_run0_eq

private def box27121_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram0_run0 0 0 0 7 (110324860391599) false).map Grid.toRows)
private def box27121_2_gram0_left : Option (Grid 12) := box27121_2_gram0_leftRows.map Grid.ofRows
private theorem box27121_2_gram0_left_eq : splitChild? row27121Orientation.signs box27121_2_gram0_run0 0 0 0 7 (110324860391599) false = box27121_2_gram0_left := by decide +kernel

private def box27121_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram0_run0 0 0 0 7 (110324860391599) true).map Grid.toRows)
private def box27121_2_gram0_right : Option (Grid 12) := box27121_2_gram0_rightRows.map Grid.ofRows
private theorem box27121_2_gram0_right_eq : splitChild? row27121Orientation.signs box27121_2_gram0_run0 0 0 0 7 (110324860391599) true = box27121_2_gram0_right := by decide +kernel

private def box27121_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram0_left.bind (run row27121Orientation.signs 5 0x73a0a0535097b0729072))).map Grid.toRows)
private def box27121_2_gram1_run0 : Option (Grid 12) := box27121_2_gram1_run0Rows.map Grid.ofRows
private theorem box27121_2_gram1_run0_eq : (box27121_2_gram0_left.bind (run row27121Orientation.signs 5 0x73a0a0535097b0729072)) = box27121_2_gram1_run0 := by decide +kernel

private theorem box27121_2_gram1_run : box27121_2_gram0_left.bind (run row27121Orientation.signs 5 0x73a0a0535097b0729072) = box27121_2_gram1_run0 :=
  box27121_2_gram1_run0_eq

private def box27121_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram1_run0 0 0 4 7 (-116184976641594) false).map Grid.toRows)
private def box27121_2_gram1_left : Option (Grid 12) := box27121_2_gram1_leftRows.map Grid.ofRows
private theorem box27121_2_gram1_left_eq : splitChild? row27121Orientation.signs box27121_2_gram1_run0 0 0 4 7 (-116184976641594) false = box27121_2_gram1_left := by decide +kernel

private def box27121_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram1_run0 0 0 4 7 (-116184976641594) true).map Grid.toRows)
private def box27121_2_gram1_right : Option (Grid 12) := box27121_2_gram1_rightRows.map Grid.ofRows
private theorem box27121_2_gram1_right_eq : splitChild? row27121Orientation.signs box27121_2_gram1_run0 0 0 4 7 (-116184976641594) true = box27121_2_gram1_right := by decide +kernel

private def box27121_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram1_left.bind (run row27121Orientation.signs 7 0x7395739450435497937571a47394))).map Grid.toRows)
private def box27121_2_gram2_run0 : Option (Grid 12) := box27121_2_gram2_run0Rows.map Grid.ofRows
private theorem box27121_2_gram2_run0_eq : (box27121_2_gram1_left.bind (run row27121Orientation.signs 7 0x7395739450435497937571a47394)) = box27121_2_gram2_run0 := by decide +kernel

private theorem box27121_2_gram2_run : box27121_2_gram1_left.bind (run row27121Orientation.signs 7 0x7395739450435497937571a47394) = box27121_2_gram2_run0 :=
  box27121_2_gram2_run0_eq

private def box27121_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram2_run0 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box27121_2_gram2_left : Option (Grid 12) := box27121_2_gram2_leftRows.map Grid.ofRows
private theorem box27121_2_gram2_left_eq : splitChild? row27121Orientation.signs box27121_2_gram2_run0 0 0 0 7 (63039195157742) false = box27121_2_gram2_left := by decide +kernel

private def box27121_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram2_run0 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box27121_2_gram2_right : Option (Grid 12) := box27121_2_gram2_rightRows.map Grid.ofRows
private theorem box27121_2_gram2_right_eq : splitChild? row27121Orientation.signs box27121_2_gram2_run0 0 0 0 7 (63039195157742) true = box27121_2_gram2_right := by decide +kernel

private def box27121_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram2_left.bind (run row27121Orientation.signs 8 0x70949074705390727451504154707130))).map Grid.toRows)
private def box27121_2_gram3_run0 : Option (Grid 12) := box27121_2_gram3_run0Rows.map Grid.ofRows
private theorem box27121_2_gram3_run0_eq : (box27121_2_gram2_left.bind (run row27121Orientation.signs 8 0x70949074705390727451504154707130)) = box27121_2_gram3_run0 := by decide +kernel

private theorem box27121_2_gram3_run : box27121_2_gram2_left.bind (run row27121Orientation.signs 8 0x70949074705390727451504154707130) = box27121_2_gram3_run0 :=
  box27121_2_gram3_run0_eq

def box27121_2_gram3 : Tree 12 := .close 8 0x70949074705390727451504154707130
private theorem box27121_2_gram3_checked : box27121_2_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_2_gram3_run (by decide +kernel)

private def box27121_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram2_right.bind (run row27121Orientation.signs 5 0x90747490907550919072))).map Grid.toRows)
private def box27121_2_gram4_run0 : Option (Grid 12) := box27121_2_gram4_run0Rows.map Grid.ofRows
private theorem box27121_2_gram4_run0_eq : (box27121_2_gram2_right.bind (run row27121Orientation.signs 5 0x90747490907550919072)) = box27121_2_gram4_run0 := by decide +kernel

private theorem box27121_2_gram4_run : box27121_2_gram2_right.bind (run row27121Orientation.signs 5 0x90747490907550919072) = box27121_2_gram4_run0 :=
  box27121_2_gram4_run0_eq

def box27121_2_gram4 : Tree 12 := .close 5 0x90747490907550919072
private theorem box27121_2_gram4_checked : box27121_2_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box27121_2_gram4_run (by decide +kernel)

def box27121_2_gram2 : Tree 12 := .split 7 0x7395739450435497937571a47394 0 7 (63039195157742) box27121_2_gram3 box27121_2_gram4
private theorem box27121_2_gram2_checked : box27121_2_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_2_gram2_run box27121_2_gram2_left_eq box27121_2_gram2_right_eq box27121_2_gram3_checked box27121_2_gram4_checked

private def box27121_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram1_right.bind (run row27121Orientation.signs 5 0x706476b26072b7407640))).map Grid.toRows)
private def box27121_2_gram5_run0 : Option (Grid 12) := box27121_2_gram5_run0Rows.map Grid.ofRows
private theorem box27121_2_gram5_run0_eq : (box27121_2_gram1_right.bind (run row27121Orientation.signs 5 0x706476b26072b7407640)) = box27121_2_gram5_run0 := by decide +kernel

private theorem box27121_2_gram5_run : box27121_2_gram1_right.bind (run row27121Orientation.signs 5 0x706476b26072b7407640) = box27121_2_gram5_run0 :=
  box27121_2_gram5_run0_eq

def box27121_2_gram5 : Tree 12 := .close 5 0x706476b26072b7407640
private theorem box27121_2_gram5_checked : box27121_2_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_2_gram5_run (by decide +kernel)

def box27121_2_gram1 : Tree 12 := .split 5 0x73a0a0535097b0729072 4 7 (-116184976641594) box27121_2_gram2 box27121_2_gram5
private theorem box27121_2_gram1_checked : box27121_2_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_2_gram1_run box27121_2_gram1_left_eq box27121_2_gram1_right_eq box27121_2_gram2_checked box27121_2_gram5_checked

private def box27121_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram0_right.bind (run row27121Orientation.signs 2 0xb0647320))).map Grid.toRows)
private def box27121_2_gram6_run0 : Option (Grid 12) := box27121_2_gram6_run0Rows.map Grid.ofRows
private theorem box27121_2_gram6_run0_eq : (box27121_2_gram0_right.bind (run row27121Orientation.signs 2 0xb0647320)) = box27121_2_gram6_run0 := by decide +kernel

private theorem box27121_2_gram6_run : box27121_2_gram0_right.bind (run row27121Orientation.signs 2 0xb0647320) = box27121_2_gram6_run0 :=
  box27121_2_gram6_run0_eq

private def box27121_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram6_run0 0 0 4 7 (-116184976641594) false).map Grid.toRows)
private def box27121_2_gram6_left : Option (Grid 12) := box27121_2_gram6_leftRows.map Grid.ofRows
private theorem box27121_2_gram6_left_eq : splitChild? row27121Orientation.signs box27121_2_gram6_run0 0 0 4 7 (-116184976641594) false = box27121_2_gram6_left := by decide +kernel

private def box27121_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram6_run0 0 0 4 7 (-116184976641594) true).map Grid.toRows)
private def box27121_2_gram6_right : Option (Grid 12) := box27121_2_gram6_rightRows.map Grid.ofRows
private theorem box27121_2_gram6_right_eq : splitChild? row27121Orientation.signs box27121_2_gram6_run0 0 0 4 7 (-116184976641594) true = box27121_2_gram6_right := by decide +kernel

private def box27121_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram6_left.bind (run row27121Orientation.signs 6 0x8695b3a8b564a873549773a4))).map Grid.toRows)
private def box27121_2_gram7_run0 : Option (Grid 12) := box27121_2_gram7_run0Rows.map Grid.ofRows
private theorem box27121_2_gram7_run0_eq : (box27121_2_gram6_left.bind (run row27121Orientation.signs 6 0x8695b3a8b564a873549773a4)) = box27121_2_gram7_run0 := by decide +kernel

private theorem box27121_2_gram7_run : box27121_2_gram6_left.bind (run row27121Orientation.signs 6 0x8695b3a8b564a873549773a4) = box27121_2_gram7_run0 :=
  box27121_2_gram7_run0_eq

private def box27121_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram7_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27121_2_gram7_left : Option (Grid 12) := box27121_2_gram7_leftRows.map Grid.ofRows
private theorem box27121_2_gram7_left_eq : splitChild? row27121Orientation.signs box27121_2_gram7_run0 0 0 0 7 (157610525625455) false = box27121_2_gram7_left := by decide +kernel

private def box27121_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram7_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27121_2_gram7_right : Option (Grid 12) := box27121_2_gram7_rightRows.map Grid.ofRows
private theorem box27121_2_gram7_right_eq : splitChild? row27121Orientation.signs box27121_2_gram7_run0 0 0 0 7 (157610525625455) true = box27121_2_gram7_right := by decide +kernel

private def box27121_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram7_left.bind (run row27121Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27121_2_gram8_run0 : Option (Grid 12) := box27121_2_gram8_run0Rows.map Grid.ofRows
private theorem box27121_2_gram8_run0_eq : (box27121_2_gram7_left.bind (run row27121Orientation.signs 2 0x90727340)) = box27121_2_gram8_run0 := by decide +kernel

private theorem box27121_2_gram8_run : box27121_2_gram7_left.bind (run row27121Orientation.signs 2 0x90727340) = box27121_2_gram8_run0 :=
  box27121_2_gram8_run0_eq

private def box27121_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram8_run0 0 0 4 7 (-160540583750453) false).map Grid.toRows)
private def box27121_2_gram8_left : Option (Grid 12) := box27121_2_gram8_leftRows.map Grid.ofRows
private theorem box27121_2_gram8_left_eq : splitChild? row27121Orientation.signs box27121_2_gram8_run0 0 0 4 7 (-160540583750453) false = box27121_2_gram8_left := by decide +kernel

private def box27121_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram8_run0 0 0 4 7 (-160540583750453) true).map Grid.toRows)
private def box27121_2_gram8_right : Option (Grid 12) := box27121_2_gram8_rightRows.map Grid.ofRows
private theorem box27121_2_gram8_right_eq : splitChild? row27121Orientation.signs box27121_2_gram8_run0 0 0 4 7 (-160540583750453) true = box27121_2_gram8_right := by decide +kernel

private def box27121_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram8_left.bind (run row27121Orientation.signs 32 0x21878296718586737692713287919281827192a06340213063207120321063b8218785b68296b3a58695738571859275b573a27382735273a07360723270713085b686957385765363b885b6b3a58695b573b7a22130b3a885b68695a8738573a273b5323270735085b68695907550415043b532b3a8549785b6719571a4a194a974a87332707340))).map Grid.toRows)
private def box27121_2_gram9_run0 : Option (Grid 12) := box27121_2_gram9_run0Rows.map Grid.ofRows
private theorem box27121_2_gram9_run0_eq : (box27121_2_gram8_left.bind (run row27121Orientation.signs 32 0x21878296718586737692713287919281827192a06340213063207120321063b8218785b68296b3a58695738571859275b573a27382735273a07360723270713085b686957385765363b885b6b3a58695b573b7a22130b3a885b68695a8738573a273b5323270735085b68695907550415043b532b3a8549785b6719571a4a194a974a87332707340)) = box27121_2_gram9_run0 := by decide +kernel

private def box27121_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram9_run0.bind (run row27121Orientation.signs 32 0x21878296718586737692713287919281827192a06340213063207120321063b8218785b68296b3a58695738571859275b573a27382735273a07360723270713085b6869573857653))).map Grid.toRows)
private def box27121_2_gram9_run32 : Option (Grid 12) := box27121_2_gram9_run32Rows.map Grid.ofRows
private theorem box27121_2_gram9_run32_eq : (box27121_2_gram9_run0.bind (run row27121Orientation.signs 32 0x21878296718586737692713287919281827192a06340213063207120321063b8218785b68296b3a58695738571859275b573a27382735273a07360723270713085b6869573857653)) = box27121_2_gram9_run32 := by decide +kernel

private def box27121_2_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram9_run32.bind (run row27121Orientation.signs 4 0x2187829671858673))).map Grid.toRows)
private def box27121_2_gram9_run64 : Option (Grid 12) := box27121_2_gram9_run64Rows.map Grid.ofRows
private theorem box27121_2_gram9_run64_eq : (box27121_2_gram9_run32.bind (run row27121Orientation.signs 4 0x2187829671858673)) = box27121_2_gram9_run64 := by decide +kernel

private theorem box27121_2_gram9_run : box27121_2_gram8_left.bind (run row27121Orientation.signs 68 0x21878296718586737692713287919281827192a06340213063207120321063b8218785b68296b3a58695738571859275b573a27382735273a07360723270713085b686957385765363b885b6b3a58695b573b7a22130b3a885b68695a8738573a273b5323270735085b68695907550415043b532b3a8549785b6719571a4a194a974a87332707340) = box27121_2_gram9_run64 :=
  run_from_eq row27121Orientation.signs 32 36 0x21878296718586737692713287919281827192a06340213063207120321063b8218785b68296b3a58695738571859275b573a27382735273a07360723270713085b686957385765363b885b6b3a58695b573b7a22130b3a885b68695a8738573a273b5323270735085b68695907550415043b532b3a8549785b6719571a4a194a974a87332707340 box27121_2_gram9_run0_eq (run_from_eq row27121Orientation.signs 32 4 0x21878296718586737692713287919281827192a06340213063207120321063b8218785b68296b3a58695738571859275b573a27382735273a07360723270713085b6869573857653 box27121_2_gram9_run32_eq (box27121_2_gram9_run64_eq))

def box27121_2_gram9 : Tree 12 := .close 68 0x21878296718586737692713287919281827192a06340213063207120321063b8218785b68296b3a58695738571859275b573a27382735273a07360723270713085b686957385765363b885b6b3a58695b573b7a22130b3a885b68695a8738573a273b5323270735085b68695907550415043b532b3a8549785b6719571a4a194a974a87332707340
private theorem box27121_2_gram9_checked : box27121_2_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27121_2_gram9_run (by decide +kernel)

private def box27121_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram8_right.bind (run row27121Orientation.signs 2 0x719571a4))).map Grid.toRows)
private def box27121_2_gram10_run0 : Option (Grid 12) := box27121_2_gram10_run0Rows.map Grid.ofRows
private theorem box27121_2_gram10_run0_eq : (box27121_2_gram8_right.bind (run row27121Orientation.signs 2 0x719571a4)) = box27121_2_gram10_run0 := by decide +kernel

private theorem box27121_2_gram10_run : box27121_2_gram8_right.bind (run row27121Orientation.signs 2 0x719571a4) = box27121_2_gram10_run0 :=
  box27121_2_gram10_run0_eq

private def box27121_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram10_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27121_2_gram10_left : Option (Grid 12) := box27121_2_gram10_leftRows.map Grid.ofRows
private theorem box27121_2_gram10_left_eq : splitChild? row27121Orientation.signs box27121_2_gram10_run0 0 0 0 7 (133967693008527) false = box27121_2_gram10_left := by decide +kernel

private def box27121_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_2_gram10_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27121_2_gram10_right : Option (Grid 12) := box27121_2_gram10_rightRows.map Grid.ofRows
private theorem box27121_2_gram10_right_eq : splitChild? row27121Orientation.signs box27121_2_gram10_run0 0 0 0 7 (133967693008527) true = box27121_2_gram10_right := by decide +kernel

private def box27121_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram10_left.bind (run row27121Orientation.signs 8 0x87408430807480738791847180717130))).map Grid.toRows)
private def box27121_2_gram11_run0 : Option (Grid 12) := box27121_2_gram11_run0Rows.map Grid.ofRows
private theorem box27121_2_gram11_run0_eq : (box27121_2_gram10_left.bind (run row27121Orientation.signs 8 0x87408430807480738791847180717130)) = box27121_2_gram11_run0 := by decide +kernel

private theorem box27121_2_gram11_run : box27121_2_gram10_left.bind (run row27121Orientation.signs 8 0x87408430807480738791847180717130) = box27121_2_gram11_run0 :=
  box27121_2_gram11_run0_eq

def box27121_2_gram11 : Tree 12 := .close 8 0x87408430807480738791847180717130
private theorem box27121_2_gram11_checked : box27121_2_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27121_2_gram11_run (by decide +kernel)

private def box27121_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram10_right.bind (run row27121Orientation.signs 8 0x70a4a074a073a043a372327073407320))).map Grid.toRows)
private def box27121_2_gram12_run0 : Option (Grid 12) := box27121_2_gram12_run0Rows.map Grid.ofRows
private theorem box27121_2_gram12_run0_eq : (box27121_2_gram10_right.bind (run row27121Orientation.signs 8 0x70a4a074a073a043a372327073407320)) = box27121_2_gram12_run0 := by decide +kernel

private theorem box27121_2_gram12_run : box27121_2_gram10_right.bind (run row27121Orientation.signs 8 0x70a4a074a073a043a372327073407320) = box27121_2_gram12_run0 :=
  box27121_2_gram12_run0_eq

def box27121_2_gram12 : Tree 12 := .close 8 0x70a4a074a073a043a372327073407320
private theorem box27121_2_gram12_checked : box27121_2_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27121_2_gram12_run (by decide +kernel)

def box27121_2_gram10 : Tree 12 := .split 2 0x719571a4 0 7 (133967693008527) box27121_2_gram11 box27121_2_gram12
private theorem box27121_2_gram10_checked : box27121_2_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27121_2_gram10_run box27121_2_gram10_left_eq box27121_2_gram10_right_eq box27121_2_gram11_checked box27121_2_gram12_checked

def box27121_2_gram8 : Tree 12 := .split 2 0x90727340 4 7 (-160540583750453) box27121_2_gram9 box27121_2_gram10
private theorem box27121_2_gram8_checked : box27121_2_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box27121_2_gram8_run box27121_2_gram8_left_eq box27121_2_gram8_right_eq box27121_2_gram9_checked box27121_2_gram10_checked

private def box27121_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram7_right.bind (run row27121Orientation.signs 22 0xa32032a7a287829686959275a87382735273a0723270a230732073a832a785b6a873a072b532327073407320))).map Grid.toRows)
private def box27121_2_gram13_run0 : Option (Grid 12) := box27121_2_gram13_run0Rows.map Grid.ofRows
private theorem box27121_2_gram13_run0_eq : (box27121_2_gram7_right.bind (run row27121Orientation.signs 22 0xa32032a7a287829686959275a87382735273a0723270a230732073a832a785b6a873a072b532327073407320)) = box27121_2_gram13_run0 := by decide +kernel

private theorem box27121_2_gram13_run : box27121_2_gram7_right.bind (run row27121Orientation.signs 22 0xa32032a7a287829686959275a87382735273a0723270a230732073a832a785b6a873a072b532327073407320) = box27121_2_gram13_run0 :=
  box27121_2_gram13_run0_eq

def box27121_2_gram13 : Tree 12 := .close 22 0xa32032a7a287829686959275a87382735273a0723270a230732073a832a785b6a873a072b532327073407320
private theorem box27121_2_gram13_checked : box27121_2_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27121_2_gram13_run (by decide +kernel)

def box27121_2_gram7 : Tree 12 := .split 6 0x8695b3a8b564a873549773a4 0 7 (157610525625455) box27121_2_gram8 box27121_2_gram13
private theorem box27121_2_gram7_checked : box27121_2_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27121_2_gram7_run box27121_2_gram7_left_eq box27121_2_gram7_right_eq box27121_2_gram8_checked box27121_2_gram13_checked

private def box27121_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_2_gram6_right.bind (run row27121Orientation.signs 13 0xb230b3203210b04232402140b3a842a7a897a29792b6b9a5a974))).map Grid.toRows)
private def box27121_2_gram14_run0 : Option (Grid 12) := box27121_2_gram14_run0Rows.map Grid.ofRows
private theorem box27121_2_gram14_run0_eq : (box27121_2_gram6_right.bind (run row27121Orientation.signs 13 0xb230b3203210b04232402140b3a842a7a897a29792b6b9a5a974)) = box27121_2_gram14_run0 := by decide +kernel

private theorem box27121_2_gram14_run : box27121_2_gram6_right.bind (run row27121Orientation.signs 13 0xb230b3203210b04232402140b3a842a7a897a29792b6b9a5a974) = box27121_2_gram14_run0 :=
  box27121_2_gram14_run0_eq

def box27121_2_gram14 : Tree 12 := .close 13 0xb230b3203210b04232402140b3a842a7a897a29792b6b9a5a974
private theorem box27121_2_gram14_checked : box27121_2_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27121_2_gram14_run (by decide +kernel)

def box27121_2_gram6 : Tree 12 := .split 2 0xb0647320 4 7 (-116184976641594) box27121_2_gram7 box27121_2_gram14
private theorem box27121_2_gram6_checked : box27121_2_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_2_gram6_run box27121_2_gram6_left_eq box27121_2_gram6_right_eq box27121_2_gram7_checked box27121_2_gram14_checked

def box27121_2_gram0 : Tree 12 := .split 12 0xa2b742b663b4a153a053b043a04385918491938190418531 0 7 (110324860391599) box27121_2_gram1 box27121_2_gram6
private theorem box27121_2_gram0_checked : box27121_2_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_2_start = true :=
  Tree.checkToFrom_split_eq box27121_2_gram0_run box27121_2_gram0_left_eq box27121_2_gram0_right_eq box27121_2_gram1_checked box27121_2_gram6_checked

def box27121_2 : CoherenceTree 12 := .box box27121_2_gram0

theorem box27121_2_checked : box27121_2.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27121_2_gram0)
    box27121_2_start_eq box27121_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
