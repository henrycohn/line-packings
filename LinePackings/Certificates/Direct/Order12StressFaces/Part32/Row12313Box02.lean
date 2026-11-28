module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12313_2_start : Option (Grid 12) := box12313_2_startRows.map Grid.ofRows
private theorem box12313_2_start_eq : (some (angleStart row12313Pattern row12313Cuts (204526754952379, 204896190859312))) = box12313_2_start := by decide +kernel

private def box12313_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_start.bind (run row12313Orientation.signs 9 0x32102130321021303210a041403121303210))).map Grid.toRows)
private def box12313_2_gram0_run0 : Option (Grid 12) := box12313_2_gram0_run0Rows.map Grid.ofRows
private theorem box12313_2_gram0_run0_eq : (box12313_2_start.bind (run row12313Orientation.signs 9 0x32102130321021303210a041403121303210)) = box12313_2_gram0_run0 := by decide +kernel

private theorem box12313_2_gram0_run : box12313_2_start.bind (run row12313Orientation.signs 9 0x32102130321021303210a041403121303210) = box12313_2_gram0_run0 :=
  box12313_2_gram0_run0_eq

private def box12313_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram0_run0 0 0 6 11 (-110324860391599) false).map Grid.toRows)
private def box12313_2_gram0_left : Option (Grid 12) := box12313_2_gram0_leftRows.map Grid.ofRows
private theorem box12313_2_gram0_left_eq : splitChild? row12313Orientation.signs box12313_2_gram0_run0 0 0 6 11 (-110324860391599) false = box12313_2_gram0_left := by decide +kernel

private def box12313_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram0_run0 0 0 6 11 (-110324860391599) true).map Grid.toRows)
private def box12313_2_gram0_right : Option (Grid 12) := box12313_2_gram0_rightRows.map Grid.ofRows
private theorem box12313_2_gram0_right_eq : splitChild? row12313Orientation.signs box12313_2_gram0_run0 0 0 6 11 (-110324860391599) true = box12313_2_gram0_right := by decide +kernel

private def box12313_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram0_left.bind (run row12313Orientation.signs 6 0x926564ba65b885b6b386b976))).map Grid.toRows)
private def box12313_2_gram1_run0 : Option (Grid 12) := box12313_2_gram1_run0Rows.map Grid.ofRows
private theorem box12313_2_gram1_run0_eq : (box12313_2_gram0_left.bind (run row12313Orientation.signs 6 0x926564ba65b885b6b386b976)) = box12313_2_gram1_run0 := by decide +kernel

private theorem box12313_2_gram1_run : box12313_2_gram0_left.bind (run row12313Orientation.signs 6 0x926564ba65b885b6b386b976) = box12313_2_gram1_run0 :=
  box12313_2_gram1_run0_eq

private def box12313_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram1_run0 0 0 9 11 (-82005977891478) false).map Grid.toRows)
private def box12313_2_gram1_left : Option (Grid 12) := box12313_2_gram1_leftRows.map Grid.ofRows
private theorem box12313_2_gram1_left_eq : splitChild? row12313Orientation.signs box12313_2_gram1_run0 0 0 9 11 (-82005977891478) false = box12313_2_gram1_left := by decide +kernel

private def box12313_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram1_run0 0 0 9 11 (-82005977891478) true).map Grid.toRows)
private def box12313_2_gram1_right : Option (Grid 12) := box12313_2_gram1_rightRows.map Grid.ofRows
private theorem box12313_2_gram1_right_eq : splitChild? row12313Orientation.signs box12313_2_gram1_run0 0 0 9 11 (-82005977891478) true = box12313_2_gram1_right := by decide +kernel

private def box12313_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram1_left.bind (run row12313Orientation.signs 30 0xa082a042403182a0a2804310a07670546054a8b2a04250424031431043b782b674a665b2b4a24021a7b9a7b64296b2958295a96474b964b9b69792b6))).map Grid.toRows)
private def box12313_2_gram2_run0 : Option (Grid 12) := box12313_2_gram2_run0Rows.map Grid.ofRows
private theorem box12313_2_gram2_run0_eq : (box12313_2_gram1_left.bind (run row12313Orientation.signs 30 0xa082a042403182a0a2804310a07670546054a8b2a04250424031431043b782b674a665b2b4a24021a7b9a7b64296b2958295a96474b964b9b69792b6)) = box12313_2_gram2_run0 := by decide +kernel

private theorem box12313_2_gram2_run : box12313_2_gram1_left.bind (run row12313Orientation.signs 30 0xa082a042403182a0a2804310a07670546054a8b2a04250424031431043b782b674a665b2b4a24021a7b9a7b64296b2958295a96474b964b9b69792b6) = box12313_2_gram2_run0 :=
  box12313_2_gram2_run0_eq

def box12313_2_gram2 : Tree 12 := .close 30 0xa082a042403182a0a2804310a07670546054a8b2a04250424031431043b782b674a665b2b4a24021a7b9a7b64296b2958295a96474b964b9b69792b6
private theorem box12313_2_gram2_checked : box12313_2_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_2_gram2_run (by decide +kernel)

private def box12313_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram1_right.bind (run row12313Orientation.signs 6 0x63b782b6b682b286829585b9))).map Grid.toRows)
private def box12313_2_gram3_run0 : Option (Grid 12) := box12313_2_gram3_run0Rows.map Grid.ofRows
private theorem box12313_2_gram3_run0_eq : (box12313_2_gram1_right.bind (run row12313Orientation.signs 6 0x63b782b6b682b286829585b9)) = box12313_2_gram3_run0 := by decide +kernel

private theorem box12313_2_gram3_run : box12313_2_gram1_right.bind (run row12313Orientation.signs 6 0x63b782b6b682b286829585b9) = box12313_2_gram3_run0 :=
  box12313_2_gram3_run0_eq

private def box12313_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram3_run0 0 0 9 11 (-48879753907682) false).map Grid.toRows)
private def box12313_2_gram3_left : Option (Grid 12) := box12313_2_gram3_leftRows.map Grid.ofRows
private theorem box12313_2_gram3_left_eq : splitChild? row12313Orientation.signs box12313_2_gram3_run0 0 0 9 11 (-48879753907682) false = box12313_2_gram3_left := by decide +kernel

private def box12313_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram3_run0 0 0 9 11 (-48879753907682) true).map Grid.toRows)
private def box12313_2_gram3_right : Option (Grid 12) := box12313_2_gram3_rightRows.map Grid.ofRows
private theorem box12313_2_gram3_right_eq : splitChild? row12313Orientation.signs box12313_2_gram3_run0 0 0 9 11 (-48879753907682) true = box12313_2_gram3_right := by decide +kernel

private def box12313_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram3_left.bind (run row12313Orientation.signs 16 0x30616031613061a4a1826082a142213042963286829585b964b992b682b6b682))).map Grid.toRows)
private def box12313_2_gram4_run0 : Option (Grid 12) := box12313_2_gram4_run0Rows.map Grid.ofRows
private theorem box12313_2_gram4_run0_eq : (box12313_2_gram3_left.bind (run row12313Orientation.signs 16 0x30616031613061a4a1826082a142213042963286829585b964b992b682b6b682)) = box12313_2_gram4_run0 := by decide +kernel

private theorem box12313_2_gram4_run : box12313_2_gram3_left.bind (run row12313Orientation.signs 16 0x30616031613061a4a1826082a142213042963286829585b964b992b682b6b682) = box12313_2_gram4_run0 :=
  box12313_2_gram4_run0_eq

def box12313_2_gram4 : Tree 12 := .close 16 0x30616031613061a4a1826082a142213042963286829585b964b992b682b6b682
private theorem box12313_2_gram4_checked : box12313_2_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box12313_2_gram4_run (by decide +kernel)

private def box12313_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram3_right.bind (run row12313Orientation.signs 1 0xb895))).map Grid.toRows)
private def box12313_2_gram5_run0 : Option (Grid 12) := box12313_2_gram5_run0Rows.map Grid.ofRows
private theorem box12313_2_gram5_run0_eq : (box12313_2_gram3_right.bind (run row12313Orientation.signs 1 0xb895)) = box12313_2_gram5_run0 := by decide +kernel

private theorem box12313_2_gram5_run : box12313_2_gram3_right.bind (run row12313Orientation.signs 1 0xb895) = box12313_2_gram5_run0 :=
  box12313_2_gram5_run0_eq

def box12313_2_gram5 : Tree 12 := .close 1 0xb895
private theorem box12313_2_gram5_checked : box12313_2_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box12313_2_gram5_run (by decide +kernel)

def box12313_2_gram3 : Tree 12 := .split 6 0x63b782b6b682b286829585b9 9 11 (-48879753907682) box12313_2_gram4 box12313_2_gram5
private theorem box12313_2_gram3_checked : box12313_2_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12313_2_gram3_run box12313_2_gram3_left_eq box12313_2_gram3_right_eq box12313_2_gram4_checked box12313_2_gram5_checked

def box12313_2_gram1 : Tree 12 := .split 6 0x926564ba65b885b6b386b976 9 11 (-82005977891478) box12313_2_gram2 box12313_2_gram3
private theorem box12313_2_gram1_checked : box12313_2_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_2_gram1_run box12313_2_gram1_left_eq box12313_2_gram1_right_eq box12313_2_gram2_checked box12313_2_gram3_checked

private theorem box12313_2_gram6_run : box12313_2_gram0_right.bind (run row12313Orientation.signs 0 0x0) = box12313_2_gram0_right :=
  run_from_zero row12313Orientation.signs 0 box12313_2_gram0_right

private def box12313_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram0_right 0 0 9 11 (-110324860391599) false).map Grid.toRows)
private def box12313_2_gram6_left : Option (Grid 12) := box12313_2_gram6_leftRows.map Grid.ofRows
private theorem box12313_2_gram6_left_eq : splitChild? row12313Orientation.signs box12313_2_gram0_right 0 0 9 11 (-110324860391599) false = box12313_2_gram6_left := by decide +kernel

private def box12313_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram0_right 0 0 9 11 (-110324860391599) true).map Grid.toRows)
private def box12313_2_gram6_right : Option (Grid 12) := box12313_2_gram6_rightRows.map Grid.ofRows
private theorem box12313_2_gram6_right_eq : splitChild? row12313Orientation.signs box12313_2_gram0_right 0 0 9 11 (-110324860391599) true = box12313_2_gram6_right := by decide +kernel

private def box12313_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram6_left.bind (run row12313Orientation.signs 3 0xb398b39792b5))).map Grid.toRows)
private def box12313_2_gram7_run0 : Option (Grid 12) := box12313_2_gram7_run0Rows.map Grid.ofRows
private theorem box12313_2_gram7_run0_eq : (box12313_2_gram6_left.bind (run row12313Orientation.signs 3 0xb398b39792b5)) = box12313_2_gram7_run0 := by decide +kernel

private theorem box12313_2_gram7_run : box12313_2_gram6_left.bind (run row12313Orientation.signs 3 0xb398b39792b5) = box12313_2_gram7_run0 :=
  box12313_2_gram7_run0_eq

private def box12313_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram7_run0 0 0 6 11 (-63039195157743) false).map Grid.toRows)
private def box12313_2_gram7_left : Option (Grid 12) := box12313_2_gram7_leftRows.map Grid.ofRows
private theorem box12313_2_gram7_left_eq : splitChild? row12313Orientation.signs box12313_2_gram7_run0 0 0 6 11 (-63039195157743) false = box12313_2_gram7_left := by decide +kernel

private def box12313_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram7_run0 0 0 6 11 (-63039195157743) true).map Grid.toRows)
private def box12313_2_gram7_right : Option (Grid 12) := box12313_2_gram7_rightRows.map Grid.ofRows
private theorem box12313_2_gram7_right_eq : splitChild? row12313Orientation.signs box12313_2_gram7_run0 0 0 6 11 (-63039195157743) true = box12313_2_gram7_right := by decide +kernel

private def box12313_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram7_left.bind (run row12313Orientation.signs 32 0xa07670b4b073b3a2b0a260a2a0824031a321a3204310a3b7a0857054a142a0425042403121304310321043977451403121304310321051b240314310b18381a2a142514240312130321032b843b7b49774a6429682b5213085b974b964b932b9a5b2b96293b8b295b962b295a7b692b682b6))).map Grid.toRows)
private def box12313_2_gram8_run0 : Option (Grid 12) := box12313_2_gram8_run0Rows.map Grid.ofRows
private theorem box12313_2_gram8_run0_eq : (box12313_2_gram7_left.bind (run row12313Orientation.signs 32 0xa07670b4b073b3a2b0a260a2a0824031a321a3204310a3b7a0857054a142a0425042403121304310321043977451403121304310321051b240314310b18381a2a142514240312130321032b843b7b49774a6429682b5213085b974b964b932b9a5b2b96293b8b295b962b295a7b692b682b6)) = box12313_2_gram8_run0 := by decide +kernel

private def box12313_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram8_run0.bind (run row12313Orientation.signs 25 0xa07670b4b073b3a2b0a260a2a0824031a321a3204310a3b7a0857054a142a042504240312130431032104397745140312130))).map Grid.toRows)
private def box12313_2_gram8_run32 : Option (Grid 12) := box12313_2_gram8_run32Rows.map Grid.ofRows
private theorem box12313_2_gram8_run32_eq : (box12313_2_gram8_run0.bind (run row12313Orientation.signs 25 0xa07670b4b073b3a2b0a260a2a0824031a321a3204310a3b7a0857054a142a042504240312130431032104397745140312130)) = box12313_2_gram8_run32 := by decide +kernel

private theorem box12313_2_gram8_run : box12313_2_gram7_left.bind (run row12313Orientation.signs 57 0xa07670b4b073b3a2b0a260a2a0824031a321a3204310a3b7a0857054a142a0425042403121304310321043977451403121304310321051b240314310b18381a2a142514240312130321032b843b7b49774a6429682b5213085b974b964b932b9a5b2b96293b8b295b962b295a7b692b682b6) = box12313_2_gram8_run32 :=
  run_from_eq row12313Orientation.signs 32 25 0xa07670b4b073b3a2b0a260a2a0824031a321a3204310a3b7a0857054a142a0425042403121304310321043977451403121304310321051b240314310b18381a2a142514240312130321032b843b7b49774a6429682b5213085b974b964b932b9a5b2b96293b8b295b962b295a7b692b682b6 box12313_2_gram8_run0_eq (box12313_2_gram8_run32_eq)

def box12313_2_gram8 : Tree 12 := .close 57 0xa07670b4b073b3a2b0a260a2a0824031a321a3204310a3b7a0857054a142a0425042403121304310321043977451403121304310321051b240314310b18381a2a142514240312130321032b843b7b49774a6429682b5213085b974b964b932b9a5b2b96293b8b295b962b295a7b692b682b6
private theorem box12313_2_gram8_checked : box12313_2_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box12313_2_gram8_run (by decide +kernel)

private def box12313_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram7_right.bind (run row12313Orientation.signs 11 0x312032a882b682b5b29592a393b8a9b7a3b7b6a7a7b6))).map Grid.toRows)
private def box12313_2_gram9_run0 : Option (Grid 12) := box12313_2_gram9_run0Rows.map Grid.ofRows
private theorem box12313_2_gram9_run0_eq : (box12313_2_gram7_right.bind (run row12313Orientation.signs 11 0x312032a882b682b5b29592a393b8a9b7a3b7b6a7a7b6)) = box12313_2_gram9_run0 := by decide +kernel

private theorem box12313_2_gram9_run : box12313_2_gram7_right.bind (run row12313Orientation.signs 11 0x312032a882b682b5b29592a393b8a9b7a3b7b6a7a7b6) = box12313_2_gram9_run0 :=
  box12313_2_gram9_run0_eq

def box12313_2_gram9 : Tree 12 := .close 11 0x312032a882b682b5b29592a393b8a9b7a3b7b6a7a7b6
private theorem box12313_2_gram9_checked : box12313_2_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box12313_2_gram9_run (by decide +kernel)

def box12313_2_gram7 : Tree 12 := .split 3 0xb398b39792b5 6 11 (-63039195157743) box12313_2_gram8 box12313_2_gram9
private theorem box12313_2_gram7_checked : box12313_2_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box12313_2_gram7_run box12313_2_gram7_left_eq box12313_2_gram7_right_eq box12313_2_gram8_checked box12313_2_gram9_checked

private theorem box12313_2_gram10_run : box12313_2_gram6_right.bind (run row12313Orientation.signs 0 0x0) = box12313_2_gram6_right :=
  run_from_zero row12313Orientation.signs 0 box12313_2_gram6_right

private def box12313_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram6_right 0 0 6 11 (-63039195157743) false).map Grid.toRows)
private def box12313_2_gram10_left : Option (Grid 12) := box12313_2_gram10_leftRows.map Grid.ofRows
private theorem box12313_2_gram10_left_eq : splitChild? row12313Orientation.signs box12313_2_gram6_right 0 0 6 11 (-63039195157743) false = box12313_2_gram10_left := by decide +kernel

private def box12313_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram6_right 0 0 6 11 (-63039195157743) true).map Grid.toRows)
private def box12313_2_gram10_right : Option (Grid 12) := box12313_2_gram10_rightRows.map Grid.ofRows
private theorem box12313_2_gram10_right_eq : splitChild? row12313Orientation.signs box12313_2_gram6_right 0 0 6 11 (-63039195157743) true = box12313_2_gram10_right := by decide +kernel

private def box12313_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram10_left.bind (run row12313Orientation.signs 3 0x63b7a7b6b386))).map Grid.toRows)
private def box12313_2_gram11_run0 : Option (Grid 12) := box12313_2_gram11_run0Rows.map Grid.ofRows
private theorem box12313_2_gram11_run0_eq : (box12313_2_gram10_left.bind (run row12313Orientation.signs 3 0x63b7a7b6b386)) = box12313_2_gram11_run0 := by decide +kernel

private theorem box12313_2_gram11_run : box12313_2_gram10_left.bind (run row12313Orientation.signs 3 0x63b7a7b6b386) = box12313_2_gram11_run0 :=
  box12313_2_gram11_run0_eq

private def box12313_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram11_run0 0 0 9 11 (-63039195157743) false).map Grid.toRows)
private def box12313_2_gram11_left : Option (Grid 12) := box12313_2_gram11_leftRows.map Grid.ofRows
private theorem box12313_2_gram11_left_eq : splitChild? row12313Orientation.signs box12313_2_gram11_run0 0 0 9 11 (-63039195157743) false = box12313_2_gram11_left := by decide +kernel

private def box12313_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram11_run0 0 0 9 11 (-63039195157743) true).map Grid.toRows)
private def box12313_2_gram11_right : Option (Grid 12) := box12313_2_gram11_rightRows.map Grid.ofRows
private theorem box12313_2_gram11_right_eq : splitChild? row12313Orientation.signs box12313_2_gram11_run0 0 0 9 11 (-63039195157743) true = box12313_2_gram11_right := by decide +kernel

private theorem box12313_2_gram12_run : box12313_2_gram11_left.bind (run row12313Orientation.signs 0 0x0) = box12313_2_gram11_left :=
  run_from_zero row12313Orientation.signs 0 box12313_2_gram11_left

private def box12313_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram11_left 0 0 6 11 (-86682027774671) false).map Grid.toRows)
private def box12313_2_gram12_left : Option (Grid 12) := box12313_2_gram12_leftRows.map Grid.ofRows
private theorem box12313_2_gram12_left_eq : splitChild? row12313Orientation.signs box12313_2_gram11_left 0 0 6 11 (-86682027774671) false = box12313_2_gram12_left := by decide +kernel

private def box12313_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram11_left 0 0 6 11 (-86682027774671) true).map Grid.toRows)
private def box12313_2_gram12_right : Option (Grid 12) := box12313_2_gram12_rightRows.map Grid.ofRows
private theorem box12313_2_gram12_right_eq : splitChild? row12313Orientation.signs box12313_2_gram11_left 0 0 6 11 (-86682027774671) true = box12313_2_gram12_right := by decide +kernel

private def box12313_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram12_left.bind (run row12313Orientation.signs 4 0xa7b692b682b6b386))).map Grid.toRows)
private def box12313_2_gram13_run0 : Option (Grid 12) := box12313_2_gram13_run0Rows.map Grid.ofRows
private theorem box12313_2_gram13_run0_eq : (box12313_2_gram12_left.bind (run row12313Orientation.signs 4 0xa7b692b682b6b386)) = box12313_2_gram13_run0 := by decide +kernel

private theorem box12313_2_gram13_run : box12313_2_gram12_left.bind (run row12313Orientation.signs 4 0xa7b692b682b6b386) = box12313_2_gram13_run0 :=
  box12313_2_gram13_run0_eq

private def box12313_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram13_run0 0 0 9 11 (-86682027774671) false).map Grid.toRows)
private def box12313_2_gram13_left : Option (Grid 12) := box12313_2_gram13_leftRows.map Grid.ofRows
private theorem box12313_2_gram13_left_eq : splitChild? row12313Orientation.signs box12313_2_gram13_run0 0 0 9 11 (-86682027774671) false = box12313_2_gram13_left := by decide +kernel

private def box12313_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram13_run0 0 0 9 11 (-86682027774671) true).map Grid.toRows)
private def box12313_2_gram13_right : Option (Grid 12) := box12313_2_gram13_rightRows.map Grid.ofRows
private theorem box12313_2_gram13_right_eq : splitChild? row12313Orientation.signs box12313_2_gram13_run0 0 0 9 11 (-86682027774671) true = box12313_2_gram13_right := by decide +kernel

private def box12313_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram13_left.bind (run row12313Orientation.signs 14 0x2130a27632b872b674a64296b2958295729585b974b964b9b19792b6))).map Grid.toRows)
private def box12313_2_gram14_run0 : Option (Grid 12) := box12313_2_gram14_run0Rows.map Grid.ofRows
private theorem box12313_2_gram14_run0_eq : (box12313_2_gram13_left.bind (run row12313Orientation.signs 14 0x2130a27632b872b674a64296b2958295729585b974b964b9b19792b6)) = box12313_2_gram14_run0 := by decide +kernel

private theorem box12313_2_gram14_run : box12313_2_gram13_left.bind (run row12313Orientation.signs 14 0x2130a27632b872b674a64296b2958295729585b974b964b9b19792b6) = box12313_2_gram14_run0 :=
  box12313_2_gram14_run0_eq

private def box12313_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram14_run0 0 0 6 11 (-98503444083135) false).map Grid.toRows)
private def box12313_2_gram14_left : Option (Grid 12) := box12313_2_gram14_leftRows.map Grid.ofRows
private theorem box12313_2_gram14_left_eq : splitChild? row12313Orientation.signs box12313_2_gram14_run0 0 0 6 11 (-98503444083135) false = box12313_2_gram14_left := by decide +kernel

private def box12313_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram14_run0 0 0 6 11 (-98503444083135) true).map Grid.toRows)
private def box12313_2_gram14_right : Option (Grid 12) := box12313_2_gram14_rightRows.map Grid.ofRows
private theorem box12313_2_gram14_right_eq : splitChild? row12313Orientation.signs box12313_2_gram14_run0 0 0 6 11 (-98503444083135) true = box12313_2_gram14_right := by decide +kernel

private def box12313_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram14_left.bind (run row12313Orientation.signs 15 0x7194917491b2b1a2a172a142213042b932b8a7b692b682b672b6b3863210))).map Grid.toRows)
private def box12313_2_gram15_run0 : Option (Grid 12) := box12313_2_gram15_run0Rows.map Grid.ofRows
private theorem box12313_2_gram15_run0_eq : (box12313_2_gram14_left.bind (run row12313Orientation.signs 15 0x7194917491b2b1a2a172a142213042b932b8a7b692b682b672b6b3863210)) = box12313_2_gram15_run0 := by decide +kernel

private theorem box12313_2_gram15_run : box12313_2_gram14_left.bind (run row12313Orientation.signs 15 0x7194917491b2b1a2a172a142213042b932b8a7b692b682b672b6b3863210) = box12313_2_gram15_run0 :=
  box12313_2_gram15_run0_eq

def box12313_2_gram15 : Tree 12 := .close 15 0x7194917491b2b1a2a172a142213042b932b8a7b692b682b672b6b3863210
private theorem box12313_2_gram15_checked : box12313_2_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box12313_2_gram15_run (by decide +kernel)

private def box12313_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram14_right.bind (run row12313Orientation.signs 13 0x71959175517491b2b1a251a2a182a1425142213032a8a3b7a7b6))).map Grid.toRows)
private def box12313_2_gram16_run0 : Option (Grid 12) := box12313_2_gram16_run0Rows.map Grid.ofRows
private theorem box12313_2_gram16_run0_eq : (box12313_2_gram14_right.bind (run row12313Orientation.signs 13 0x71959175517491b2b1a251a2a182a1425142213032a8a3b7a7b6)) = box12313_2_gram16_run0 := by decide +kernel

private theorem box12313_2_gram16_run : box12313_2_gram14_right.bind (run row12313Orientation.signs 13 0x71959175517491b2b1a251a2a182a1425142213032a8a3b7a7b6) = box12313_2_gram16_run0 :=
  box12313_2_gram16_run0_eq

def box12313_2_gram16 : Tree 12 := .close 13 0x71959175517491b2b1a251a2a182a1425142213032a8a3b7a7b6
private theorem box12313_2_gram16_checked : box12313_2_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box12313_2_gram16_run (by decide +kernel)

def box12313_2_gram14 : Tree 12 := .split 14 0x2130a27632b872b674a64296b2958295729585b974b964b9b19792b6 6 11 (-98503444083135) box12313_2_gram15 box12313_2_gram16
private theorem box12313_2_gram14_checked : box12313_2_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box12313_2_gram14_run box12313_2_gram14_left_eq box12313_2_gram14_right_eq box12313_2_gram15_checked box12313_2_gram16_checked

private def box12313_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram13_right.bind (run row12313Orientation.signs 9 0x4031437553b874a64296829585b964b9a9b7))).map Grid.toRows)
private def box12313_2_gram17_run0 : Option (Grid 12) := box12313_2_gram17_run0Rows.map Grid.ofRows
private theorem box12313_2_gram17_run0_eq : (box12313_2_gram13_right.bind (run row12313Orientation.signs 9 0x4031437553b874a64296829585b964b9a9b7)) = box12313_2_gram17_run0 := by decide +kernel

private theorem box12313_2_gram17_run : box12313_2_gram13_right.bind (run row12313Orientation.signs 9 0x4031437553b874a64296829585b964b9a9b7) = box12313_2_gram17_run0 :=
  box12313_2_gram17_run0_eq

private def box12313_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram17_run0 0 0 6 11 (-98503444083135) false).map Grid.toRows)
private def box12313_2_gram17_left : Option (Grid 12) := box12313_2_gram17_leftRows.map Grid.ofRows
private theorem box12313_2_gram17_left_eq : splitChild? row12313Orientation.signs box12313_2_gram17_run0 0 0 6 11 (-98503444083135) false = box12313_2_gram17_left := by decide +kernel

private def box12313_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram17_run0 0 0 6 11 (-98503444083135) true).map Grid.toRows)
private def box12313_2_gram17_right : Option (Grid 12) := box12313_2_gram17_rightRows.map Grid.ofRows
private theorem box12313_2_gram17_right_eq : splitChild? row12313Orientation.signs box12313_2_gram17_run0 0 0 6 11 (-98503444083135) true = box12313_2_gram17_right := by decide +kernel

private def box12313_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram17_left.bind (run row12313Orientation.signs 24 0xa042403142a043104296a27672954375a082a042a0414031431064ba64b953b8a197a9b6a7b697b692b6b38640314310))).map Grid.toRows)
private def box12313_2_gram18_run0 : Option (Grid 12) := box12313_2_gram18_run0Rows.map Grid.ofRows
private theorem box12313_2_gram18_run0_eq : (box12313_2_gram17_left.bind (run row12313Orientation.signs 24 0xa042403142a043104296a27672954375a082a042a0414031431064ba64b953b8a197a9b6a7b697b692b6b38640314310)) = box12313_2_gram18_run0 := by decide +kernel

private theorem box12313_2_gram18_run : box12313_2_gram17_left.bind (run row12313Orientation.signs 24 0xa042403142a043104296a27672954375a082a042a0414031431064ba64b953b8a197a9b6a7b697b692b6b38640314310) = box12313_2_gram18_run0 :=
  box12313_2_gram18_run0_eq

def box12313_2_gram18 : Tree 12 := .close 24 0xa042403142a043104296a27672954375a082a042a0414031431064ba64b953b8a197a9b6a7b697b692b6b38640314310
private theorem box12313_2_gram18_checked : box12313_2_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box12313_2_gram18_run (by decide +kernel)

private def box12313_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram17_right.bind (run row12313Orientation.signs 25 0xa09440a2a0829052a0425042403142a0431050a8a597a9b6a8b690a4a082a042a0414031431086b9a9b7a197a9b6a7b697b6))).map Grid.toRows)
private def box12313_2_gram19_run0 : Option (Grid 12) := box12313_2_gram19_run0Rows.map Grid.ofRows
private theorem box12313_2_gram19_run0_eq : (box12313_2_gram17_right.bind (run row12313Orientation.signs 25 0xa09440a2a0829052a0425042403142a0431050a8a597a9b6a8b690a4a082a042a0414031431086b9a9b7a197a9b6a7b697b6)) = box12313_2_gram19_run0 := by decide +kernel

private theorem box12313_2_gram19_run : box12313_2_gram17_right.bind (run row12313Orientation.signs 25 0xa09440a2a0829052a0425042403142a0431050a8a597a9b6a8b690a4a082a042a0414031431086b9a9b7a197a9b6a7b697b6) = box12313_2_gram19_run0 :=
  box12313_2_gram19_run0_eq

def box12313_2_gram19 : Tree 12 := .close 25 0xa09440a2a0829052a0425042403142a0431050a8a597a9b6a8b690a4a082a042a0414031431086b9a9b7a197a9b6a7b697b6
private theorem box12313_2_gram19_checked : box12313_2_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box12313_2_gram19_run (by decide +kernel)

def box12313_2_gram17 : Tree 12 := .split 9 0x4031437553b874a64296829585b964b9a9b7 6 11 (-98503444083135) box12313_2_gram18 box12313_2_gram19
private theorem box12313_2_gram17_checked : box12313_2_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box12313_2_gram17_run box12313_2_gram17_left_eq box12313_2_gram17_right_eq box12313_2_gram18_checked box12313_2_gram19_checked

def box12313_2_gram13 : Tree 12 := .split 4 0xa7b692b682b6b386 9 11 (-86682027774671) box12313_2_gram14 box12313_2_gram17
private theorem box12313_2_gram13_checked : box12313_2_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box12313_2_gram13_run box12313_2_gram13_left_eq box12313_2_gram13_right_eq box12313_2_gram14_checked box12313_2_gram17_checked

private def box12313_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram12_right.bind (run row12313Orientation.signs 4 0x87a6a7b692b682b6))).map Grid.toRows)
private def box12313_2_gram20_run0 : Option (Grid 12) := box12313_2_gram20_run0Rows.map Grid.ofRows
private theorem box12313_2_gram20_run0_eq : (box12313_2_gram12_right.bind (run row12313Orientation.signs 4 0x87a6a7b692b682b6)) = box12313_2_gram20_run0 := by decide +kernel

private theorem box12313_2_gram20_run : box12313_2_gram12_right.bind (run row12313Orientation.signs 4 0x87a6a7b692b682b6) = box12313_2_gram20_run0 :=
  box12313_2_gram20_run0_eq

private def box12313_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram20_run0 0 0 9 11 (-86682027774671) false).map Grid.toRows)
private def box12313_2_gram20_left : Option (Grid 12) := box12313_2_gram20_leftRows.map Grid.ofRows
private theorem box12313_2_gram20_left_eq : splitChild? row12313Orientation.signs box12313_2_gram20_run0 0 0 9 11 (-86682027774671) false = box12313_2_gram20_left := by decide +kernel

private def box12313_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram20_run0 0 0 9 11 (-86682027774671) true).map Grid.toRows)
private def box12313_2_gram20_right : Option (Grid 12) := box12313_2_gram20_rightRows.map Grid.ofRows
private theorem box12313_2_gram20_right_eq : splitChild? row12313Orientation.signs box12313_2_gram20_run0 0 0 9 11 (-86682027774671) true = box12313_2_gram20_right := by decide +kernel

private def box12313_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram20_left.bind (run row12313Orientation.signs 32 0x31a2a382a372a1424271726142518231a321326081606130213051206310321032a8508661a46082a1425142a32142a02130a120321060a8a082a0412130321082a3a18221303210213072ba32a874a64296a086b295829585b965b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_2_gram21_run0 : Option (Grid 12) := box12313_2_gram21_run0Rows.map Grid.ofRows
private theorem box12313_2_gram21_run0_eq : (box12313_2_gram20_left.bind (run row12313Orientation.signs 32 0x31a2a382a372a1424271726142518231a321326081606130213051206310321032a8508661a46082a1425142a32142a02130a120321060a8a082a0412130321082a3a18221303210213072ba32a874a64296a086b295829585b965b964b9a3b7b39792b6)) = box12313_2_gram21_run0 := by decide +kernel

private def box12313_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram21_run0.bind (run row12313Orientation.signs 18 0x31a2a382a372a1424271726142518231a321326081606130213051206310321032a85086))).map Grid.toRows)
private def box12313_2_gram21_run32 : Option (Grid 12) := box12313_2_gram21_run32Rows.map Grid.ofRows
private theorem box12313_2_gram21_run32_eq : (box12313_2_gram21_run0.bind (run row12313Orientation.signs 18 0x31a2a382a372a1424271726142518231a321326081606130213051206310321032a85086)) = box12313_2_gram21_run32 := by decide +kernel

private theorem box12313_2_gram21_run : box12313_2_gram20_left.bind (run row12313Orientation.signs 50 0x31a2a382a372a1424271726142518231a321326081606130213051206310321032a8508661a46082a1425142a32142a02130a120321060a8a082a0412130321082a3a18221303210213072ba32a874a64296a086b295829585b965b964b9a3b7b39792b6) = box12313_2_gram21_run32 :=
  run_from_eq row12313Orientation.signs 32 18 0x31a2a382a372a1424271726142518231a321326081606130213051206310321032a8508661a46082a1425142a32142a02130a120321060a8a082a0412130321082a3a18221303210213072ba32a874a64296a086b295829585b965b964b9a3b7b39792b6 box12313_2_gram21_run0_eq (box12313_2_gram21_run32_eq)

def box12313_2_gram21 : Tree 12 := .close 50 0x31a2a382a372a1424271726142518231a321326081606130213051206310321032a8508661a46082a1425142a32142a02130a120321060a8a082a0412130321082a3a18221303210213072ba32a874a64296a086b295829585b965b964b9a3b7b39792b6
private theorem box12313_2_gram21_checked : box12313_2_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box12313_2_gram21_run (by decide +kernel)

private def box12313_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram20_right.bind (run row12313Orientation.signs 9 0x53b874a6829586b985b974b964b9a9b797b6))).map Grid.toRows)
private def box12313_2_gram22_run0 : Option (Grid 12) := box12313_2_gram22_run0Rows.map Grid.ofRows
private theorem box12313_2_gram22_run0_eq : (box12313_2_gram20_right.bind (run row12313Orientation.signs 9 0x53b874a6829586b985b974b964b9a9b797b6)) = box12313_2_gram22_run0 := by decide +kernel

private theorem box12313_2_gram22_run : box12313_2_gram20_right.bind (run row12313Orientation.signs 9 0x53b874a6829586b985b974b964b9a9b797b6) = box12313_2_gram22_run0 :=
  box12313_2_gram22_run0_eq

private def box12313_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram22_run0 0 0 6 11 (-74860611466207) false).map Grid.toRows)
private def box12313_2_gram22_left : Option (Grid 12) := box12313_2_gram22_leftRows.map Grid.ofRows
private theorem box12313_2_gram22_left_eq : splitChild? row12313Orientation.signs box12313_2_gram22_run0 0 0 6 11 (-74860611466207) false = box12313_2_gram22_left := by decide +kernel

private def box12313_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram22_run0 0 0 6 11 (-74860611466207) true).map Grid.toRows)
private def box12313_2_gram22_right : Option (Grid 12) := box12313_2_gram22_rightRows.map Grid.ofRows
private theorem box12313_2_gram22_right_eq : splitChild? row12313Orientation.signs box12313_2_gram22_run0 0 0 6 11 (-74860611466207) true = box12313_2_gram22_right := by decide +kernel

private def box12313_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram22_left.bind (run row12313Orientation.signs 27 0x54212130321051975194917451422130321074a932a8a8b697a64296829591a4213086b964b964a932a8a3b7a9b6a8b6a7b692b6b386))).map Grid.toRows)
private def box12313_2_gram23_run0 : Option (Grid 12) := box12313_2_gram23_run0Rows.map Grid.ofRows
private theorem box12313_2_gram23_run0_eq : (box12313_2_gram22_left.bind (run row12313Orientation.signs 27 0x54212130321051975194917451422130321074a932a8a8b697a64296829591a4213086b964b964a932a8a3b7a9b6a8b6a7b692b6b386)) = box12313_2_gram23_run0 := by decide +kernel

private theorem box12313_2_gram23_run : box12313_2_gram22_left.bind (run row12313Orientation.signs 27 0x54212130321051975194917451422130321074a932a8a8b697a64296829591a4213086b964b964a932a8a3b7a9b6a8b6a7b692b6b386) = box12313_2_gram23_run0 :=
  box12313_2_gram23_run0_eq

def box12313_2_gram23 : Tree 12 := .close 27 0x54212130321051975194917451422130321074a932a8a8b697a64296829591a4213086b964b964a932a8a3b7a9b6a8b6a7b692b6b386
private theorem box12313_2_gram23_checked : box12313_2_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box12313_2_gram23_run (by decide +kernel)

private def box12313_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram22_right.bind (run row12313Orientation.signs 32 0x719591a451a45142a13232412130321032a8a3b7b38787b697a6429642a58295437592655362213086b965b974a964a965b853a832a8a3b7a597b387a9b6a7b697b687b692b6))).map Grid.toRows)
private def box12313_2_gram24_run0 : Option (Grid 12) := box12313_2_gram24_run0Rows.map Grid.ofRows
private theorem box12313_2_gram24_run0_eq : (box12313_2_gram22_right.bind (run row12313Orientation.signs 32 0x719591a451a45142a13232412130321032a8a3b7b38787b697a6429642a58295437592655362213086b965b974a964a965b853a832a8a3b7a597b387a9b6a7b697b687b692b6)) = box12313_2_gram24_run0 := by decide +kernel

private def box12313_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram24_run0.bind (run row12313Orientation.signs 3 0x719591a451a4))).map Grid.toRows)
private def box12313_2_gram24_run32 : Option (Grid 12) := box12313_2_gram24_run32Rows.map Grid.ofRows
private theorem box12313_2_gram24_run32_eq : (box12313_2_gram24_run0.bind (run row12313Orientation.signs 3 0x719591a451a4)) = box12313_2_gram24_run32 := by decide +kernel

private theorem box12313_2_gram24_run : box12313_2_gram22_right.bind (run row12313Orientation.signs 35 0x719591a451a45142a13232412130321032a8a3b7b38787b697a6429642a58295437592655362213086b965b974a964a965b853a832a8a3b7a597b387a9b6a7b697b687b692b6) = box12313_2_gram24_run32 :=
  run_from_eq row12313Orientation.signs 32 3 0x719591a451a45142a13232412130321032a8a3b7b38787b697a6429642a58295437592655362213086b965b974a964a965b853a832a8a3b7a597b387a9b6a7b697b687b692b6 box12313_2_gram24_run0_eq (box12313_2_gram24_run32_eq)

def box12313_2_gram24 : Tree 12 := .close 35 0x719591a451a45142a13232412130321032a8a3b7b38787b697a6429642a58295437592655362213086b965b974a964a965b853a832a8a3b7a597b387a9b6a7b697b687b692b6
private theorem box12313_2_gram24_checked : box12313_2_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box12313_2_gram24_run (by decide +kernel)

def box12313_2_gram22 : Tree 12 := .split 9 0x53b874a6829586b985b974b964b9a9b797b6 6 11 (-74860611466207) box12313_2_gram23 box12313_2_gram24
private theorem box12313_2_gram22_checked : box12313_2_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box12313_2_gram22_run box12313_2_gram22_left_eq box12313_2_gram22_right_eq box12313_2_gram23_checked box12313_2_gram24_checked

def box12313_2_gram20 : Tree 12 := .split 4 0x87a6a7b692b682b6 9 11 (-86682027774671) box12313_2_gram21 box12313_2_gram22
private theorem box12313_2_gram20_checked : box12313_2_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box12313_2_gram20_run box12313_2_gram20_left_eq box12313_2_gram20_right_eq box12313_2_gram21_checked box12313_2_gram22_checked

def box12313_2_gram12 : Tree 12 := .split 0 0x0 6 11 (-86682027774671) box12313_2_gram13 box12313_2_gram20
private theorem box12313_2_gram12_checked : box12313_2_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box12313_2_gram12_run box12313_2_gram12_left_eq box12313_2_gram12_right_eq box12313_2_gram13_checked box12313_2_gram20_checked

private def box12313_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram11_right.bind (run row12313Orientation.signs 32 0x321021966195917561a4917451747183745381a26152a142514242a032602130431074a64296a286a0868295926591a451746082403164803260a120431087b986b985b965b984b974b953b8519774a6a0868295b9854375926591a484a26082403142a06480a1205120431086b985b965b984b953b8a0865086a0768295b985437592656082403186b985b965b953b8b38774a642968295b9854375926587b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7))).map Grid.toRows)
private def box12313_2_gram25_run0 : Option (Grid 12) := box12313_2_gram25_run0Rows.map Grid.ofRows
private theorem box12313_2_gram25_run0_eq : (box12313_2_gram11_right.bind (run row12313Orientation.signs 32 0x321021966195917561a4917451747183745381a26152a142514242a032602130431074a64296a286a0868295926591a451746082403164803260a120431087b986b985b965b984b974b953b8519774a6a0868295b9854375926591a484a26082403142a06480a1205120431086b985b965b984b953b8a0865086a0768295b985437592656082403186b985b965b953b8b38774a642968295b9854375926587b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7)) = box12313_2_gram25_run0 := by decide +kernel

private def box12313_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram25_run0.bind (run row12313Orientation.signs 32 0x321021966195917561a4917451747183745381a26152a142514242a032602130431074a64296a286a0868295926591a451746082403164803260a120431087b986b985b965b984b974b953b8519774a6a0868295b9854375926591a484a26082403142a06480a1205120431086b985b965b984b953b8a0865086a0768295b98543759265))).map Grid.toRows)
private def box12313_2_gram25_run32 : Option (Grid 12) := box12313_2_gram25_run32Rows.map Grid.ofRows
private theorem box12313_2_gram25_run32_eq : (box12313_2_gram25_run0.bind (run row12313Orientation.signs 32 0x321021966195917561a4917451747183745381a26152a142514242a032602130431074a64296a286a0868295926591a451746082403164803260a120431087b986b985b965b984b974b953b8519774a6a0868295b9854375926591a484a26082403142a06480a1205120431086b985b965b984b953b8a0865086a0768295b98543759265)) = box12313_2_gram25_run32 := by decide +kernel

private def box12313_2_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram25_run32.bind (run row12313Orientation.signs 32 0x321021966195917561a4917451747183745381a26152a142514242a032602130431074a64296a286a0868295926591a451746082403164803260a120431087b986b985b9))).map Grid.toRows)
private def box12313_2_gram25_run64 : Option (Grid 12) := box12313_2_gram25_run64Rows.map Grid.ofRows
private theorem box12313_2_gram25_run64_eq : (box12313_2_gram25_run32.bind (run row12313Orientation.signs 32 0x321021966195917561a4917451747183745381a26152a142514242a032602130431074a64296a286a0868295926591a451746082403164803260a120431087b986b985b9)) = box12313_2_gram25_run64 := by decide +kernel

private def box12313_2_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram25_run64.bind (run row12313Orientation.signs 2 0x32102196))).map Grid.toRows)
private def box12313_2_gram25_run96 : Option (Grid 12) := box12313_2_gram25_run96Rows.map Grid.ofRows
private theorem box12313_2_gram25_run96_eq : (box12313_2_gram25_run64.bind (run row12313Orientation.signs 2 0x32102196)) = box12313_2_gram25_run96 := by decide +kernel

private theorem box12313_2_gram25_run : box12313_2_gram11_right.bind (run row12313Orientation.signs 98 0x321021966195917561a4917451747183745381a26152a142514242a032602130431074a64296a286a0868295926591a451746082403164803260a120431087b986b985b965b984b974b953b8519774a6a0868295b9854375926591a484a26082403142a06480a1205120431086b985b965b984b953b8a0865086a0768295b985437592656082403186b985b965b953b8b38774a642968295b9854375926587b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7) = box12313_2_gram25_run96 :=
  run_from_eq row12313Orientation.signs 32 66 0x321021966195917561a4917451747183745381a26152a142514242a032602130431074a64296a286a0868295926591a451746082403164803260a120431087b986b985b965b984b974b953b8519774a6a0868295b9854375926591a484a26082403142a06480a1205120431086b985b965b984b953b8a0865086a0768295b985437592656082403186b985b965b953b8b38774a642968295b9854375926587b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7 box12313_2_gram25_run0_eq (run_from_eq row12313Orientation.signs 32 34 0x321021966195917561a4917451747183745381a26152a142514242a032602130431074a64296a286a0868295926591a451746082403164803260a120431087b986b985b965b984b974b953b8519774a6a0868295b9854375926591a484a26082403142a06480a1205120431086b985b965b984b953b8a0865086a0768295b98543759265 box12313_2_gram25_run32_eq (run_from_eq row12313Orientation.signs 32 2 0x321021966195917561a4917451747183745381a26152a142514242a032602130431074a64296a286a0868295926591a451746082403164803260a120431087b986b985b9 box12313_2_gram25_run64_eq (box12313_2_gram25_run96_eq)))

def box12313_2_gram25 : Tree 12 := .close 98 0x321021966195917561a4917451747183745381a26152a142514242a032602130431074a64296a286a0868295926591a451746082403164803260a120431087b986b985b965b984b974b953b8519774a6a0868295b9854375926591a484a26082403142a06480a1205120431086b985b965b984b953b8a0865086a0768295b985437592656082403186b985b965b953b8b38774a642968295b9854375926587b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7
private theorem box12313_2_gram25_checked : box12313_2_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box12313_2_gram25_run (by decide +kernel)

def box12313_2_gram11 : Tree 12 := .split 3 0x63b7a7b6b386 9 11 (-63039195157743) box12313_2_gram12 box12313_2_gram25
private theorem box12313_2_gram11_checked : box12313_2_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_2_gram11_run box12313_2_gram11_left_eq box12313_2_gram11_right_eq box12313_2_gram12_checked box12313_2_gram25_checked

private def box12313_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram10_right.bind (run row12313Orientation.signs 15 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6))).map Grid.toRows)
private def box12313_2_gram26_run0 : Option (Grid 12) := box12313_2_gram26_run0Rows.map Grid.ofRows
private theorem box12313_2_gram26_run0_eq : (box12313_2_gram10_right.bind (run row12313Orientation.signs 15 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6)) = box12313_2_gram26_run0 := by decide +kernel

private theorem box12313_2_gram26_run : box12313_2_gram10_right.bind (run row12313Orientation.signs 15 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6) = box12313_2_gram26_run0 :=
  box12313_2_gram26_run0_eq

private def box12313_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram26_run0 0 0 9 11 (-63039195157743) false).map Grid.toRows)
private def box12313_2_gram26_left : Option (Grid 12) := box12313_2_gram26_leftRows.map Grid.ofRows
private theorem box12313_2_gram26_left_eq : splitChild? row12313Orientation.signs box12313_2_gram26_run0 0 0 9 11 (-63039195157743) false = box12313_2_gram26_left := by decide +kernel

private def box12313_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_2_gram26_run0 0 0 9 11 (-63039195157743) true).map Grid.toRows)
private def box12313_2_gram26_right : Option (Grid 12) := box12313_2_gram26_rightRows.map Grid.ofRows
private theorem box12313_2_gram26_right_eq : splitChild? row12313Orientation.signs box12313_2_gram26_run0 0 0 9 11 (-63039195157743) true = box12313_2_gram26_right := by decide +kernel

private def box12313_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram26_left.bind (run row12313Orientation.signs 32 0x54212130321032a8a3b751974296b386829591a451a45142a13292712130321097a6429642a591a4a132213064a932a8a3b763b7a597b387a9b687b672b6b386829585b9a9b763b7b6a7b387a7b697b687b692b6))).map Grid.toRows)
private def box12313_2_gram27_run0 : Option (Grid 12) := box12313_2_gram27_run0Rows.map Grid.ofRows
private theorem box12313_2_gram27_run0_eq : (box12313_2_gram26_left.bind (run row12313Orientation.signs 32 0x54212130321032a8a3b751974296b386829591a451a45142a13292712130321097a6429642a591a4a132213064a932a8a3b763b7a597b387a9b687b672b6b386829585b9a9b763b7b6a7b387a7b697b687b692b6)) = box12313_2_gram27_run0 := by decide +kernel

private def box12313_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram27_run0.bind (run row12313Orientation.signs 10 0x54212130321032a8a3b751974296b386829591a4))).map Grid.toRows)
private def box12313_2_gram27_run32 : Option (Grid 12) := box12313_2_gram27_run32Rows.map Grid.ofRows
private theorem box12313_2_gram27_run32_eq : (box12313_2_gram27_run0.bind (run row12313Orientation.signs 10 0x54212130321032a8a3b751974296b386829591a4)) = box12313_2_gram27_run32 := by decide +kernel

private theorem box12313_2_gram27_run : box12313_2_gram26_left.bind (run row12313Orientation.signs 42 0x54212130321032a8a3b751974296b386829591a451a45142a13292712130321097a6429642a591a4a132213064a932a8a3b763b7a597b387a9b687b672b6b386829585b9a9b763b7b6a7b387a7b697b687b692b6) = box12313_2_gram27_run32 :=
  run_from_eq row12313Orientation.signs 32 10 0x54212130321032a8a3b751974296b386829591a451a45142a13292712130321097a6429642a591a4a132213064a932a8a3b763b7a597b387a9b687b672b6b386829585b9a9b763b7b6a7b387a7b697b687b692b6 box12313_2_gram27_run0_eq (box12313_2_gram27_run32_eq)

def box12313_2_gram27 : Tree 12 := .close 42 0x54212130321032a8a3b751974296b386829591a451a45142a13292712130321097a6429642a591a4a132213064a932a8a3b763b7a597b387a9b687b672b6b386829585b9a9b763b7b6a7b387a7b697b687b692b6
private theorem box12313_2_gram27_checked : box12313_2_gram27.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box12313_2_gram27_run (by decide +kernel)

private def box12313_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_2_gram26_right.bind (run row12313Orientation.signs 21 0x219772b6926591a4213065b965b832a8a197a9b697b68295b98591a485b9a9b7a3b797b6b38692b5b2a5))).map Grid.toRows)
private def box12313_2_gram28_run0 : Option (Grid 12) := box12313_2_gram28_run0Rows.map Grid.ofRows
private theorem box12313_2_gram28_run0_eq : (box12313_2_gram26_right.bind (run row12313Orientation.signs 21 0x219772b6926591a4213065b965b832a8a197a9b697b68295b98591a485b9a9b7a3b797b6b38692b5b2a5)) = box12313_2_gram28_run0 := by decide +kernel

private theorem box12313_2_gram28_run : box12313_2_gram26_right.bind (run row12313Orientation.signs 21 0x219772b6926591a4213065b965b832a8a197a9b697b68295b98591a485b9a9b7a3b797b6b38692b5b2a5) = box12313_2_gram28_run0 :=
  box12313_2_gram28_run0_eq

def box12313_2_gram28 : Tree 12 := .close 21 0x219772b6926591a4213065b965b832a8a197a9b697b68295b98591a485b9a9b7a3b797b6b38692b5b2a5
private theorem box12313_2_gram28_checked : box12313_2_gram28.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box12313_2_gram28_run (by decide +kernel)

def box12313_2_gram26 : Tree 12 := .split 15 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6 9 11 (-63039195157743) box12313_2_gram27 box12313_2_gram28
private theorem box12313_2_gram26_checked : box12313_2_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_2_gram26_run box12313_2_gram26_left_eq box12313_2_gram26_right_eq box12313_2_gram27_checked box12313_2_gram28_checked

def box12313_2_gram10 : Tree 12 := .split 0 0x0 6 11 (-63039195157743) box12313_2_gram11 box12313_2_gram26
private theorem box12313_2_gram10_checked : box12313_2_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box12313_2_gram10_run box12313_2_gram10_left_eq box12313_2_gram10_right_eq box12313_2_gram11_checked box12313_2_gram26_checked

def box12313_2_gram6 : Tree 12 := .split 0 0x0 9 11 (-110324860391599) box12313_2_gram7 box12313_2_gram10
private theorem box12313_2_gram6_checked : box12313_2_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_2_gram6_run box12313_2_gram6_left_eq box12313_2_gram6_right_eq box12313_2_gram7_checked box12313_2_gram10_checked

def box12313_2_gram0 : Tree 12 := .split 9 0x32102130321021303210a041403121303210 6 11 (-110324860391599) box12313_2_gram1 box12313_2_gram6
private theorem box12313_2_gram0_checked : box12313_2_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_2_start = true :=
  Tree.checkToFrom_split_eq box12313_2_gram0_run box12313_2_gram0_left_eq box12313_2_gram0_right_eq box12313_2_gram1_checked box12313_2_gram6_checked

def box12313_2 : CoherenceTree 12 := .box box12313_2_gram0

theorem box12313_2_checked : box12313_2.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12313_2_gram0)
    box12313_2_start_eq box12313_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
