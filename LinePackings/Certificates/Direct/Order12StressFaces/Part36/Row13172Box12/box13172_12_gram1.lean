module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.Bounds

/-! # Gram checks for row 13172 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram0_left.bind (run row13172Orientation.signs 3 0x875353a743a1))).map Grid.toRows)
private def box13172_12_gram1_run0 : Option (Grid 12) := box13172_12_gram1_run0Rows.map Grid.ofRows
private theorem box13172_12_gram1_run0_eq : (box13172_12_gram0_left.bind (run row13172Orientation.signs 3 0x875353a743a1)) = box13172_12_gram1_run0 := by decide +kernel

private theorem box13172_12_gram1_run : box13172_12_gram0_left.bind (run row13172Orientation.signs 3 0x875353a743a1) = box13172_12_gram1_run0 :=
  box13172_12_gram1_run0_eq

private def box13172_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram1_run0 0 0 3 4 (74306476992456) false).map Grid.toRows)
private def box13172_12_gram1_left : Option (Grid 12) := box13172_12_gram1_leftRows.map Grid.ofRows
private theorem box13172_12_gram1_left_eq : splitChild? row13172Orientation.signs box13172_12_gram1_run0 0 0 3 4 (74306476992456) false = box13172_12_gram1_left := by decide +kernel

private def box13172_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram1_run0 0 0 3 4 (74306476992456) true).map Grid.toRows)
private def box13172_12_gram1_right : Option (Grid 12) := box13172_12_gram1_rightRows.map Grid.ofRows
private theorem box13172_12_gram1_right_eq : splitChild? row13172Orientation.signs box13172_12_gram1_run0 0 0 3 4 (74306476992456) true = box13172_12_gram1_right := by decide +kernel

private def box13172_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram1_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_12_gram2_run0 : Option (Grid 12) := box13172_12_gram2_run0Rows.map Grid.ofRows
private theorem box13172_12_gram2_run0_eq : (box13172_12_gram1_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_12_gram2_run0 := by decide +kernel

private theorem box13172_12_gram2_run : box13172_12_gram1_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_12_gram2_run0 :=
  box13172_12_gram2_run0_eq

private def box13172_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram2_run0 0 0 3 10 (-166925020174882) false).map Grid.toRows)
private def box13172_12_gram2_left : Option (Grid 12) := box13172_12_gram2_leftRows.map Grid.ofRows
private theorem box13172_12_gram2_left_eq : splitChild? row13172Orientation.signs box13172_12_gram2_run0 0 0 3 10 (-166925020174882) false = box13172_12_gram2_left := by decide +kernel

private def box13172_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram2_run0 0 0 3 10 (-166925020174882) true).map Grid.toRows)
private def box13172_12_gram2_right : Option (Grid 12) := box13172_12_gram2_rightRows.map Grid.ofRows
private theorem box13172_12_gram2_right_eq : splitChild? row13172Orientation.signs box13172_12_gram2_run0 0 0 3 10 (-166925020174882) true = box13172_12_gram2_right := by decide +kernel

private def box13172_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram2_left.bind (run row13172Orientation.signs 28 0xa0434385537454b374838473845343a1a13053b8b385b3a453745483847343a1a03187a0a13053b853a7b3a470a3a873a07343a1a831a031))).map Grid.toRows)
private def box13172_12_gram3_run0 : Option (Grid 12) := box13172_12_gram3_run0Rows.map Grid.ofRows
private theorem box13172_12_gram3_run0_eq : (box13172_12_gram2_left.bind (run row13172Orientation.signs 28 0xa0434385537454b374838473845343a1a13053b8b385b3a453745483847343a1a03187a0a13053b853a7b3a470a3a873a07343a1a831a031)) = box13172_12_gram3_run0 := by decide +kernel

private theorem box13172_12_gram3_run : box13172_12_gram2_left.bind (run row13172Orientation.signs 28 0xa0434385537454b374838473845343a1a13053b8b385b3a453745483847343a1a03187a0a13053b853a7b3a470a3a873a07343a1a831a031) = box13172_12_gram3_run0 :=
  box13172_12_gram3_run0_eq

def box13172_12_gram3 : Tree 12 := .close 28 0xa0434385537454b374838473845343a1a13053b8b385b3a453745483847343a1a03187a0a13053b853a7b3a470a3a873a07343a1a831a031
private theorem box13172_12_gram3_checked : box13172_12_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram3_run (by decide +kernel)

private def box13172_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram2_right.bind (run row13172Orientation.signs 26 0x93b8b3a793b6b78363b8b3a8b3a7a8738753537453a7a57454838473875353a7a5745483847387307043407163a770a3a073a031))).map Grid.toRows)
private def box13172_12_gram4_run0 : Option (Grid 12) := box13172_12_gram4_run0Rows.map Grid.ofRows
private theorem box13172_12_gram4_run0_eq : (box13172_12_gram2_right.bind (run row13172Orientation.signs 26 0x93b8b3a793b6b78363b8b3a8b3a7a8738753537453a7a57454838473875353a7a5745483847387307043407163a770a3a073a031)) = box13172_12_gram4_run0 := by decide +kernel

private theorem box13172_12_gram4_run : box13172_12_gram2_right.bind (run row13172Orientation.signs 26 0x93b8b3a793b6b78363b8b3a8b3a7a8738753537453a7a57454838473875353a7a5745483847387307043407163a770a3a073a031) = box13172_12_gram4_run0 :=
  box13172_12_gram4_run0_eq

private def box13172_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram4_run0 0 0 3 4 (50447319238457) false).map Grid.toRows)
private def box13172_12_gram4_left : Option (Grid 12) := box13172_12_gram4_leftRows.map Grid.ofRows
private theorem box13172_12_gram4_left_eq : splitChild? row13172Orientation.signs box13172_12_gram4_run0 0 0 3 4 (50447319238457) false = box13172_12_gram4_left := by decide +kernel

private def box13172_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram4_run0 0 0 3 4 (50447319238457) true).map Grid.toRows)
private def box13172_12_gram4_right : Option (Grid 12) := box13172_12_gram4_rightRows.map Grid.ofRows
private theorem box13172_12_gram4_right_eq : splitChild? row13172Orientation.signs box13172_12_gram4_run0 0 0 3 4 (50447319238457) true = box13172_12_gram4_right := by decide +kernel

private def box13172_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram4_left.bind (run row13172Orientation.signs 9 0x875353845374748354838453537454838473))).map Grid.toRows)
private def box13172_12_gram5_run0 : Option (Grid 12) := box13172_12_gram5_run0Rows.map Grid.ofRows
private theorem box13172_12_gram5_run0_eq : (box13172_12_gram4_left.bind (run row13172Orientation.signs 9 0x875353845374748354838453537454838473)) = box13172_12_gram5_run0 := by decide +kernel

private theorem box13172_12_gram5_run : box13172_12_gram4_left.bind (run row13172Orientation.signs 9 0x875353845374748354838453537454838473) = box13172_12_gram5_run0 :=
  box13172_12_gram5_run0_eq

def box13172_12_gram5 : Tree 12 := .close 9 0x875353845374748354838453537454838473
private theorem box13172_12_gram5_checked : box13172_12_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram5_run (by decide +kernel)

private def box13172_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram4_right.bind (run row13172Orientation.signs 32 0xa9b860a8a87387539243324042b5b2969243324042b5b2969243324042b5b29653745483924342b5a0b45374b2969243324042b5b296928682544270327060b854838473b043a04370434031))).map Grid.toRows)
private def box13172_12_gram6_run0 : Option (Grid 12) := box13172_12_gram6_run0Rows.map Grid.ofRows
private theorem box13172_12_gram6_run0_eq : (box13172_12_gram4_right.bind (run row13172Orientation.signs 32 0xa9b860a8a87387539243324042b5b2969243324042b5b2969243324042b5b29653745483924342b5a0b45374b2969243324042b5b296928682544270327060b854838473b043a04370434031)) = box13172_12_gram6_run0 := by decide +kernel

private def box13172_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram6_run0.bind (run row13172Orientation.signs 6 0xa9b860a8a873875392433240))).map Grid.toRows)
private def box13172_12_gram6_run32 : Option (Grid 12) := box13172_12_gram6_run32Rows.map Grid.ofRows
private theorem box13172_12_gram6_run32_eq : (box13172_12_gram6_run0.bind (run row13172Orientation.signs 6 0xa9b860a8a873875392433240)) = box13172_12_gram6_run32 := by decide +kernel

private theorem box13172_12_gram6_run : box13172_12_gram4_right.bind (run row13172Orientation.signs 38 0xa9b860a8a87387539243324042b5b2969243324042b5b2969243324042b5b29653745483924342b5a0b45374b2969243324042b5b296928682544270327060b854838473b043a04370434031) = box13172_12_gram6_run32 :=
  run_from_eq row13172Orientation.signs 32 6 0xa9b860a8a87387539243324042b5b2969243324042b5b2969243324042b5b29653745483924342b5a0b45374b2969243324042b5b296928682544270327060b854838473b043a04370434031 box13172_12_gram6_run0_eq (box13172_12_gram6_run32_eq)

private def box13172_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram6_run32 0 0 3 10 (-146092255298003) false).map Grid.toRows)
private def box13172_12_gram6_left : Option (Grid 12) := box13172_12_gram6_leftRows.map Grid.ofRows
private theorem box13172_12_gram6_left_eq : splitChild? row13172Orientation.signs box13172_12_gram6_run32 0 0 3 10 (-146092255298003) false = box13172_12_gram6_left := by decide +kernel

private def box13172_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram6_run32 0 0 3 10 (-146092255298003) true).map Grid.toRows)
private def box13172_12_gram6_right : Option (Grid 12) := box13172_12_gram6_rightRows.map Grid.ofRows
private theorem box13172_12_gram6_right_eq : splitChild? row13172Orientation.signs box13172_12_gram6_run32 0 0 3 10 (-146092255298003) true = box13172_12_gram6_right := by decide +kernel

private def box13172_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram6_left.bind (run row13172Orientation.signs 21 0x32a7a29672b5b783b253a9439243a962324093b853a8b3a792a642a6a296b7a5b3a4a583a873a2736420))).map Grid.toRows)
private def box13172_12_gram7_run0 : Option (Grid 12) := box13172_12_gram7_run0Rows.map Grid.ofRows
private theorem box13172_12_gram7_run0_eq : (box13172_12_gram6_left.bind (run row13172Orientation.signs 21 0x32a7a29672b5b783b253a9439243a962324093b853a8b3a792a642a6a296b7a5b3a4a583a873a2736420)) = box13172_12_gram7_run0 := by decide +kernel

private theorem box13172_12_gram7_run : box13172_12_gram6_left.bind (run row13172Orientation.signs 21 0x32a7a29672b5b783b253a9439243a962324093b853a8b3a792a642a6a296b7a5b3a4a583a873a2736420) = box13172_12_gram7_run0 :=
  box13172_12_gram7_run0_eq

def box13172_12_gram7 : Tree 12 := .close 21 0x32a7a29672b5b783b253a9439243a962324093b853a8b3a792a642a6a296b7a5b3a4a583a873a2736420
private theorem box13172_12_gram7_checked : box13172_12_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram7_run (by decide +kernel)

private def box13172_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram6_right.bind (run row13172Orientation.signs 27 0x906260a8a87387538453a072a9b853a8a574537454b3a873875353a8a574537454b353a8b3a7a296b7839243a9b893b8b3a8a873a043))).map Grid.toRows)
private def box13172_12_gram8_run0 : Option (Grid 12) := box13172_12_gram8_run0Rows.map Grid.ofRows
private theorem box13172_12_gram8_run0_eq : (box13172_12_gram6_right.bind (run row13172Orientation.signs 27 0x906260a8a87387538453a072a9b853a8a574537454b3a873875353a8a574537454b353a8b3a7a296b7839243a9b893b8b3a8a873a043)) = box13172_12_gram8_run0 := by decide +kernel

private theorem box13172_12_gram8_run : box13172_12_gram6_right.bind (run row13172Orientation.signs 27 0x906260a8a87387538453a072a9b853a8a574537454b3a873875353a8a574537454b353a8b3a7a296b7839243a9b893b8b3a8a873a043) = box13172_12_gram8_run0 :=
  box13172_12_gram8_run0_eq

private def box13172_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram8_run0 0 0 3 4 (62376898115456) false).map Grid.toRows)
private def box13172_12_gram8_left : Option (Grid 12) := box13172_12_gram8_leftRows.map Grid.ofRows
private theorem box13172_12_gram8_left_eq : splitChild? row13172Orientation.signs box13172_12_gram8_run0 0 0 3 4 (62376898115456) false = box13172_12_gram8_left := by decide +kernel

private def box13172_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram8_run0 0 0 3 4 (62376898115456) true).map Grid.toRows)
private def box13172_12_gram8_right : Option (Grid 12) := box13172_12_gram8_rightRows.map Grid.ofRows
private theorem box13172_12_gram8_right_eq : splitChild? row13172Orientation.signs box13172_12_gram8_run0 0 0 3 4 (62376898115456) true = box13172_12_gram8_right := by decide +kernel

private def box13172_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram8_left.bind (run row13172Orientation.signs 27 0x934232404230432032a7a29672b5b7a49384a97474838453b25397439780324093845384908453747483548384738453804370434031))).map Grid.toRows)
private def box13172_12_gram9_run0 : Option (Grid 12) := box13172_12_gram9_run0Rows.map Grid.ofRows
private theorem box13172_12_gram9_run0_eq : (box13172_12_gram8_left.bind (run row13172Orientation.signs 27 0x934232404230432032a7a29672b5b7a49384a97474838453b25397439780324093845384908453747483548384738453804370434031)) = box13172_12_gram9_run0 := by decide +kernel

private theorem box13172_12_gram9_run : box13172_12_gram8_left.bind (run row13172Orientation.signs 27 0x934232404230432032a7a29672b5b7a49384a97474838453b25397439780324093845384908453747483548384738453804370434031) = box13172_12_gram9_run0 :=
  box13172_12_gram9_run0_eq

def box13172_12_gram9 : Tree 12 := .close 27 0x934232404230432032a7a29672b5b7a49384a97474838453b25397439780324093845384908453747483548384738453804370434031
private theorem box13172_12_gram9_checked : box13172_12_gram9.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram9_run (by decide +kernel)

private def box13172_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram8_right.bind (run row13172Orientation.signs 13 0x9783974393429740324092a642a6a27397804270324064204031))).map Grid.toRows)
private def box13172_12_gram10_run0 : Option (Grid 12) := box13172_12_gram10_run0Rows.map Grid.ofRows
private theorem box13172_12_gram10_run0_eq : (box13172_12_gram8_right.bind (run row13172Orientation.signs 13 0x9783974393429740324092a642a6a27397804270324064204031)) = box13172_12_gram10_run0 := by decide +kernel

private theorem box13172_12_gram10_run : box13172_12_gram8_right.bind (run row13172Orientation.signs 13 0x9783974393429740324092a642a6a27397804270324064204031) = box13172_12_gram10_run0 :=
  box13172_12_gram10_run0_eq

def box13172_12_gram10 : Tree 12 := .close 13 0x9783974393429740324092a642a6a27397804270324064204031
private theorem box13172_12_gram10_checked : box13172_12_gram10.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram10_run (by decide +kernel)

def box13172_12_gram8 : Tree 12 := .split 27 0x906260a8a87387538453a072a9b853a8a574537454b3a873875353a8a574537454b353a8b3a7a296b7839243a9b893b8b3a8a873a043 3 4 (62376898115456) box13172_12_gram9 box13172_12_gram10
private theorem box13172_12_gram8_checked : box13172_12_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram8_run box13172_12_gram8_left_eq box13172_12_gram8_right_eq box13172_12_gram9_checked box13172_12_gram10_checked

def box13172_12_gram6 : Tree 12 := .split 38 0xa9b860a8a87387539243324042b5b2969243324042b5b2969243324042b5b29653745483924342b5a0b45374b2969243324042b5b296928682544270327060b854838473b043a04370434031 3 10 (-146092255298003) box13172_12_gram7 box13172_12_gram8
private theorem box13172_12_gram6_checked : box13172_12_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram6_run box13172_12_gram6_left_eq box13172_12_gram6_right_eq box13172_12_gram7_checked box13172_12_gram8_checked

def box13172_12_gram4 : Tree 12 := .split 26 0x93b8b3a793b6b78363b8b3a8b3a7a8738753537453a7a57454838473875353a7a5745483847387307043407163a770a3a073a031 3 4 (50447319238457) box13172_12_gram5 box13172_12_gram6
private theorem box13172_12_gram4_checked : box13172_12_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram4_run box13172_12_gram4_left_eq box13172_12_gram4_right_eq box13172_12_gram5_checked box13172_12_gram6_checked

def box13172_12_gram2 : Tree 12 := .split 1 0x4031 3 10 (-166925020174882) box13172_12_gram3 box13172_12_gram4
private theorem box13172_12_gram2_checked : box13172_12_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram2_run box13172_12_gram2_left_eq box13172_12_gram2_right_eq box13172_12_gram3_checked box13172_12_gram4_checked

private def box13172_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram1_right.bind (run row13172Orientation.signs 9 0x93b663b890b863a7b3a4b0a4a04390414031))).map Grid.toRows)
private def box13172_12_gram11_run0 : Option (Grid 12) := box13172_12_gram11_run0Rows.map Grid.ofRows
private theorem box13172_12_gram11_run0_eq : (box13172_12_gram1_right.bind (run row13172Orientation.signs 9 0x93b663b890b863a7b3a4b0a4a04390414031)) = box13172_12_gram11_run0 := by decide +kernel

private theorem box13172_12_gram11_run : box13172_12_gram1_right.bind (run row13172Orientation.signs 9 0x93b663b890b863a7b3a4b0a4a04390414031) = box13172_12_gram11_run0 :=
  box13172_12_gram11_run0_eq

private def box13172_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram11_run0 0 0 3 10 (-154443407789979) false).map Grid.toRows)
private def box13172_12_gram11_left : Option (Grid 12) := box13172_12_gram11_leftRows.map Grid.ofRows
private theorem box13172_12_gram11_left_eq : splitChild? row13172Orientation.signs box13172_12_gram11_run0 0 0 3 10 (-154443407789979) false = box13172_12_gram11_left := by decide +kernel

private def box13172_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram11_run0 0 0 3 10 (-154443407789979) true).map Grid.toRows)
private def box13172_12_gram11_right : Option (Grid 12) := box13172_12_gram11_rightRows.map Grid.ofRows
private theorem box13172_12_gram11_right_eq : splitChild? row13172Orientation.signs box13172_12_gram11_run0 0 0 3 10 (-154443407789979) true = box13172_12_gram11_right := by decide +kernel

private def box13172_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram11_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_12_gram12_run0 : Option (Grid 12) := box13172_12_gram12_run0Rows.map Grid.ofRows
private theorem box13172_12_gram12_run0_eq : (box13172_12_gram11_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_12_gram12_run0 := by decide +kernel

private theorem box13172_12_gram12_run : box13172_12_gram11_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_12_gram12_run0 :=
  box13172_12_gram12_run0_eq

def box13172_12_gram12 : Tree 12 := .close 1 0xa043
private theorem box13172_12_gram12_checked : box13172_12_gram12.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram12_run (by decide +kernel)

private theorem box13172_12_gram13_run : box13172_12_gram11_right.bind (run row13172Orientation.signs 0 0x0) = box13172_12_gram11_right :=
  run_from_zero row13172Orientation.signs 0 box13172_12_gram11_right

private def box13172_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram11_right 0 0 3 4 (96927778196049) false).map Grid.toRows)
private def box13172_12_gram13_left : Option (Grid 12) := box13172_12_gram13_leftRows.map Grid.ofRows
private theorem box13172_12_gram13_left_eq : splitChild? row13172Orientation.signs box13172_12_gram11_right 0 0 3 4 (96927778196049) false = box13172_12_gram13_left := by decide +kernel

private def box13172_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram11_right 0 0 3 4 (96927778196049) true).map Grid.toRows)
private def box13172_12_gram13_right : Option (Grid 12) := box13172_12_gram13_rightRows.map Grid.ofRows
private theorem box13172_12_gram13_right_eq : splitChild? row13172Orientation.signs box13172_12_gram11_right 0 0 3 4 (96927778196049) true = box13172_12_gram13_right := by decide +kernel

private def box13172_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram13_left.bind (run row13172Orientation.signs 19 0xa0b48753b043b3a753a7a5745480847390438470b740874093b8b3a4b0a4a043704350434031))).map Grid.toRows)
private def box13172_12_gram14_run0 : Option (Grid 12) := box13172_12_gram14_run0Rows.map Grid.ofRows
private theorem box13172_12_gram14_run0_eq : (box13172_12_gram13_left.bind (run row13172Orientation.signs 19 0xa0b48753b043b3a753a7a5745480847390438470b740874093b8b3a4b0a4a043704350434031)) = box13172_12_gram14_run0 := by decide +kernel

private theorem box13172_12_gram14_run : box13172_12_gram13_left.bind (run row13172Orientation.signs 19 0xa0b48753b043b3a753a7a5745480847390438470b740874093b8b3a4b0a4a043704350434031) = box13172_12_gram14_run0 :=
  box13172_12_gram14_run0_eq

private def box13172_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram14_run0 0 0 3 10 (-139851449105552) false).map Grid.toRows)
private def box13172_12_gram14_left : Option (Grid 12) := box13172_12_gram14_leftRows.map Grid.ofRows
private theorem box13172_12_gram14_left_eq : splitChild? row13172Orientation.signs box13172_12_gram14_run0 0 0 3 10 (-139851449105552) false = box13172_12_gram14_left := by decide +kernel

private def box13172_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram14_run0 0 0 3 10 (-139851449105552) true).map Grid.toRows)
private def box13172_12_gram14_right : Option (Grid 12) := box13172_12_gram14_rightRows.map Grid.ofRows
private theorem box13172_12_gram14_right_eq : splitChild? row13172Orientation.signs box13172_12_gram14_run0 0 0 3 10 (-139851449105552) true = box13172_12_gram14_right := by decide +kernel

private def box13172_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram14_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_12_gram15_run0 : Option (Grid 12) := box13172_12_gram15_run0Rows.map Grid.ofRows
private theorem box13172_12_gram15_run0_eq : (box13172_12_gram14_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_12_gram15_run0 := by decide +kernel

private theorem box13172_12_gram15_run : box13172_12_gram14_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_12_gram15_run0 :=
  box13172_12_gram15_run0_eq

def box13172_12_gram15 : Tree 12 := .close 1 0xa043
private theorem box13172_12_gram15_checked : box13172_12_gram15.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram15_run (by decide +kernel)

private def box13172_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram14_right.bind (run row13172Orientation.signs 32 0x439242319240324042302130432032a742a6a296a962906292a6a273924332406420a29642b5b2969243324042b5b296924342b5b296924332a04270a9b842a6a276a8b376a370a363a0b3a7a086a8b3b7a360a8b3a7a8b3a873))).map Grid.toRows)
private def box13172_12_gram16_run0 : Option (Grid 12) := box13172_12_gram16_run0Rows.map Grid.ofRows
private theorem box13172_12_gram16_run0_eq : (box13172_12_gram14_right.bind (run row13172Orientation.signs 32 0x439242319240324042302130432032a742a6a296a962906292a6a273924332406420a29642b5b2969243324042b5b296924342b5b296924332a04270a9b842a6a276a8b376a370a363a0b3a7a086a8b3b7a360a8b3a7a8b3a873)) = box13172_12_gram16_run0 := by decide +kernel

private def box13172_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram16_run0.bind (run row13172Orientation.signs 13 0x439242319240324042302130432032a742a6a296a962906292a6))).map Grid.toRows)
private def box13172_12_gram16_run32 : Option (Grid 12) := box13172_12_gram16_run32Rows.map Grid.ofRows
private theorem box13172_12_gram16_run32_eq : (box13172_12_gram16_run0.bind (run row13172Orientation.signs 13 0x439242319240324042302130432032a742a6a296a962906292a6)) = box13172_12_gram16_run32 := by decide +kernel

private theorem box13172_12_gram16_run : box13172_12_gram14_right.bind (run row13172Orientation.signs 45 0x439242319240324042302130432032a742a6a296a962906292a6a273924332406420a29642b5b2969243324042b5b296924342b5b296924332a04270a9b842a6a276a8b376a370a363a0b3a7a086a8b3b7a360a8b3a7a8b3a873) = box13172_12_gram16_run32 :=
  run_from_eq row13172Orientation.signs 32 13 0x439242319240324042302130432032a742a6a296a962906292a6a273924332406420a29642b5b2969243324042b5b296924342b5b296924332a04270a9b842a6a276a8b376a370a363a0b3a7a086a8b3b7a360a8b3a7a8b3a873 box13172_12_gram16_run0_eq (box13172_12_gram16_run32_eq)

def box13172_12_gram16 : Tree 12 := .close 45 0x439242319240324042302130432032a742a6a296a962906292a6a273924332406420a29642b5b2969243324042b5b296924342b5b296924332a04270a9b842a6a276a8b376a370a363a0b3a7a086a8b3b7a360a8b3a7a8b3a873
private theorem box13172_12_gram16_checked : box13172_12_gram16.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram16_run (by decide +kernel)

def box13172_12_gram14 : Tree 12 := .split 19 0xa0b48753b043b3a753a7a5745480847390438470b740874093b8b3a4b0a4a043704350434031 3 10 (-139851449105552) box13172_12_gram15 box13172_12_gram16
private theorem box13172_12_gram14_checked : box13172_12_gram14.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram14_run box13172_12_gram14_left_eq box13172_12_gram14_right_eq box13172_12_gram15_checked box13172_12_gram16_checked

private def box13172_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram13_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_12_gram17_run0 : Option (Grid 12) := box13172_12_gram17_run0Rows.map Grid.ofRows
private theorem box13172_12_gram17_run0_eq : (box13172_12_gram13_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_12_gram17_run0 := by decide +kernel

private theorem box13172_12_gram17_run : box13172_12_gram13_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_12_gram17_run0 :=
  box13172_12_gram17_run0_eq

def box13172_12_gram17 : Tree 12 := .close 1 0xa043
private theorem box13172_12_gram17_checked : box13172_12_gram17.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram17_run (by decide +kernel)

def box13172_12_gram13 : Tree 12 := .split 0 0x0 3 4 (96927778196049) box13172_12_gram14 box13172_12_gram17
private theorem box13172_12_gram13_checked : box13172_12_gram13.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram13_run box13172_12_gram13_left_eq box13172_12_gram13_right_eq box13172_12_gram14_checked box13172_12_gram17_checked

def box13172_12_gram11 : Tree 12 := .split 9 0x93b663b890b863a7b3a4b0a4a04390414031 3 10 (-154443407789979) box13172_12_gram12 box13172_12_gram13
private theorem box13172_12_gram11_checked : box13172_12_gram11.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram11_run box13172_12_gram11_left_eq box13172_12_gram11_right_eq box13172_12_gram12_checked box13172_12_gram13_checked

def box13172_12_gram1 : Tree 12 := .split 3 0x875353a743a1 3 4 (74306476992456) box13172_12_gram2 box13172_12_gram11
theorem box13172_12_gram1_checked : box13172_12_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram1_run box13172_12_gram1_left_eq box13172_12_gram1_right_eq box13172_12_gram2_checked box13172_12_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
