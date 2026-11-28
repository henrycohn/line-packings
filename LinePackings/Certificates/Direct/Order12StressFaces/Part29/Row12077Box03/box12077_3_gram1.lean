module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box03.Bounds

/-! # Gram checks for row 12077 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram0_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_3_gram1_run0 : Option (Grid 12) := box12077_3_gram1_run0Rows.map Grid.ofRows
private theorem box12077_3_gram1_run0_eq : (box12077_3_gram0_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_3_gram1_run0 := by decide +kernel

private theorem box12077_3_gram1_run : box12077_3_gram0_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_3_gram1_run0 :=
  box12077_3_gram1_run0_eq

private def box12077_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram1_run0 0 0 10 11 (-111046945961444) false).map Grid.toRows)
private def box12077_3_gram1_left : Option (Grid 12) := box12077_3_gram1_leftRows.map Grid.ofRows
private theorem box12077_3_gram1_left_eq : splitChild? row12077Orientation.signs box12077_3_gram1_run0 0 0 10 11 (-111046945961444) false = box12077_3_gram1_left := by decide +kernel

private def box12077_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram1_run0 0 0 10 11 (-111046945961444) true).map Grid.toRows)
private def box12077_3_gram1_right : Option (Grid 12) := box12077_3_gram1_rightRows.map Grid.ofRows
private theorem box12077_3_gram1_right_eq : splitChild? row12077Orientation.signs box12077_3_gram1_run0 0 0 10 11 (-111046945961444) true = box12077_3_gram1_right := by decide +kernel

private def box12077_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12077_3_gram2_run0 : Option (Grid 12) := box12077_3_gram2_run0Rows.map Grid.ofRows
private theorem box12077_3_gram2_run0_eq : (box12077_3_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_3_gram2_run0 := by decide +kernel

private theorem box12077_3_gram2_run : box12077_3_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_3_gram2_run0 :=
  box12077_3_gram2_run0_eq

private def box12077_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram2_run0 0 0 8 10 (-158156286363845) false).map Grid.toRows)
private def box12077_3_gram2_left : Option (Grid 12) := box12077_3_gram2_leftRows.map Grid.ofRows
private theorem box12077_3_gram2_left_eq : splitChild? row12077Orientation.signs box12077_3_gram2_run0 0 0 8 10 (-158156286363845) false = box12077_3_gram2_left := by decide +kernel

private def box12077_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram2_run0 0 0 8 10 (-158156286363845) true).map Grid.toRows)
private def box12077_3_gram2_right : Option (Grid 12) := box12077_3_gram2_rightRows.map Grid.ofRows
private theorem box12077_3_gram2_right_eq : splitChild? row12077Orientation.signs box12077_3_gram2_run0 0 0 8 10 (-158156286363845) true = box12077_3_gram2_right := by decide +kernel

private def box12077_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram2_left.bind (run row12077Orientation.signs 32 0x923193212130321021a9a1b732a6a685b194a684b463a16384a291a26582436161302130321042a921a963983298619860848193a1638163603240313260613093b843b86398b3a793b643a6428682a5a685a385a285a684608491a2658284b984a963b8b4a853a8b3a782a5a295a985a385))).map Grid.toRows)
private def box12077_3_gram3_run0 : Option (Grid 12) := box12077_3_gram3_run0Rows.map Grid.ofRows
private theorem box12077_3_gram3_run0_eq : (box12077_3_gram2_left.bind (run row12077Orientation.signs 32 0x923193212130321021a9a1b732a6a685b194a684b463a16384a291a26582436161302130321042a921a963983298619860848193a1638163603240313260613093b843b86398b3a793b643a6428682a5a685a385a285a684608491a2658284b984a963b8b4a853a8b3a782a5a295a985a385)) = box12077_3_gram3_run0 := by decide +kernel

private def box12077_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram3_run0.bind (run row12077Orientation.signs 25 0x923193212130321021a9a1b732a6a685b194a684b463a16384a291a26582436161302130321042a921a96398329861986084))).map Grid.toRows)
private def box12077_3_gram3_run32 : Option (Grid 12) := box12077_3_gram3_run32Rows.map Grid.ofRows
private theorem box12077_3_gram3_run32_eq : (box12077_3_gram3_run0.bind (run row12077Orientation.signs 25 0x923193212130321021a9a1b732a6a685b194a684b463a16384a291a26582436161302130321042a921a96398329861986084)) = box12077_3_gram3_run32 := by decide +kernel

private theorem box12077_3_gram3_run : box12077_3_gram2_left.bind (run row12077Orientation.signs 57 0x923193212130321021a9a1b732a6a685b194a684b463a16384a291a26582436161302130321042a921a963983298619860848193a1638163603240313260613093b843b86398b3a793b643a6428682a5a685a385a285a684608491a2658284b984a963b8b4a853a8b3a782a5a295a985a385) = box12077_3_gram3_run32 :=
  run_from_eq row12077Orientation.signs 32 25 0x923193212130321021a9a1b732a6a685b194a684b463a16384a291a26582436161302130321042a921a963983298619860848193a1638163603240313260613093b843b86398b3a793b643a6428682a5a685a385a285a684608491a2658284b984a963b8b4a853a8b3a782a5a295a985a385 box12077_3_gram3_run0_eq (box12077_3_gram3_run32_eq)

def box12077_3_gram3 : Tree 12 := .close 57 0x923193212130321021a9a1b732a6a685b194a684b463a16384a291a26582436161302130321042a921a963983298619860848193a1638163603240313260613093b843b86398b3a793b643a6428682a5a685a385a285a684608491a2658284b984a963b8b4a853a8b3a782a5a295a985a385
private theorem box12077_3_gram3_checked : box12077_3_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram3_run (by decide +kernel)

private def box12077_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram2_right.bind (run row12077Orientation.signs 2 0xa385a285))).map Grid.toRows)
private def box12077_3_gram4_run0 : Option (Grid 12) := box12077_3_gram4_run0Rows.map Grid.ofRows
private theorem box12077_3_gram4_run0_eq : (box12077_3_gram2_right.bind (run row12077Orientation.signs 2 0xa385a285)) = box12077_3_gram4_run0 := by decide +kernel

private theorem box12077_3_gram4_run : box12077_3_gram2_right.bind (run row12077Orientation.signs 2 0xa385a285) = box12077_3_gram4_run0 :=
  box12077_3_gram4_run0_eq

private def box12077_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram4_run0 0 0 10 11 (-158156286363845) false).map Grid.toRows)
private def box12077_3_gram4_left : Option (Grid 12) := box12077_3_gram4_leftRows.map Grid.ofRows
private theorem box12077_3_gram4_left_eq : splitChild? row12077Orientation.signs box12077_3_gram4_run0 0 0 10 11 (-158156286363845) false = box12077_3_gram4_left := by decide +kernel

private def box12077_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram4_run0 0 0 10 11 (-158156286363845) true).map Grid.toRows)
private def box12077_3_gram4_right : Option (Grid 12) := box12077_3_gram4_rightRows.map Grid.ofRows
private theorem box12077_3_gram4_right_eq : splitChild? row12077Orientation.signs box12077_3_gram4_run0 0 0 10 11 (-158156286363845) true = box12077_3_gram4_right := by decide +kernel

private def box12077_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram4_left.bind (run row12077Orientation.signs 3 0xa6b8a3b7b3a7))).map Grid.toRows)
private def box12077_3_gram5_run0 : Option (Grid 12) := box12077_3_gram5_run0Rows.map Grid.ofRows
private theorem box12077_3_gram5_run0_eq : (box12077_3_gram4_left.bind (run row12077Orientation.signs 3 0xa6b8a3b7b3a7)) = box12077_3_gram5_run0 := by decide +kernel

private theorem box12077_3_gram5_run : box12077_3_gram4_left.bind (run row12077Orientation.signs 3 0xa6b8a3b7b3a7) = box12077_3_gram5_run0 :=
  box12077_3_gram5_run0_eq

private def box12077_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram5_run0 0 0 8 10 (-134601616162645) false).map Grid.toRows)
private def box12077_3_gram5_left : Option (Grid 12) := box12077_3_gram5_leftRows.map Grid.ofRows
private theorem box12077_3_gram5_left_eq : splitChild? row12077Orientation.signs box12077_3_gram5_run0 0 0 8 10 (-134601616162645) false = box12077_3_gram5_left := by decide +kernel

private def box12077_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram5_run0 0 0 8 10 (-134601616162645) true).map Grid.toRows)
private def box12077_3_gram5_right : Option (Grid 12) := box12077_3_gram5_rightRows.map Grid.ofRows
private theorem box12077_3_gram5_right_eq : splitChild? row12077Orientation.signs box12077_3_gram5_run0 0 0 8 10 (-134601616162645) true = box12077_3_gram5_right := by decide +kernel

private def box12077_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram5_left.bind (run row12077Orientation.signs 29 0x406360323241403121306320432043b842a632a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684))).map Grid.toRows)
private def box12077_3_gram6_run0 : Option (Grid 12) := box12077_3_gram6_run0Rows.map Grid.ofRows
private theorem box12077_3_gram6_run0_eq : (box12077_3_gram5_left.bind (run row12077Orientation.signs 29 0x406360323241403121306320432043b842a632a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684)) = box12077_3_gram6_run0 := by decide +kernel

private theorem box12077_3_gram6_run : box12077_3_gram5_left.bind (run row12077Orientation.signs 29 0x406360323241403121306320432043b842a632a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684) = box12077_3_gram6_run0 :=
  box12077_3_gram6_run0_eq

def box12077_3_gram6 : Tree 12 := .close 29 0x406360323241403121306320432043b842a632a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684
private theorem box12077_3_gram6_checked : box12077_3_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram6_run (by decide +kernel)

private def box12077_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram5_right.bind (run row12077Orientation.signs 1 0x84a6))).map Grid.toRows)
private def box12077_3_gram7_run0 : Option (Grid 12) := box12077_3_gram7_run0Rows.map Grid.ofRows
private theorem box12077_3_gram7_run0_eq : (box12077_3_gram5_right.bind (run row12077Orientation.signs 1 0x84a6)) = box12077_3_gram7_run0 := by decide +kernel

private theorem box12077_3_gram7_run : box12077_3_gram5_right.bind (run row12077Orientation.signs 1 0x84a6) = box12077_3_gram7_run0 :=
  box12077_3_gram7_run0_eq

private def box12077_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram7_run0 0 0 10 11 (-181710956565045) false).map Grid.toRows)
private def box12077_3_gram7_left : Option (Grid 12) := box12077_3_gram7_leftRows.map Grid.ofRows
private theorem box12077_3_gram7_left_eq : splitChild? row12077Orientation.signs box12077_3_gram7_run0 0 0 10 11 (-181710956565045) false = box12077_3_gram7_left := by decide +kernel

private def box12077_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram7_run0 0 0 10 11 (-181710956565045) true).map Grid.toRows)
private def box12077_3_gram7_right : Option (Grid 12) := box12077_3_gram7_rightRows.map Grid.ofRows
private theorem box12077_3_gram7_right_eq : splitChild? row12077Orientation.signs box12077_3_gram7_run0 0 0 10 11 (-181710956565045) true = box12077_3_gram7_right := by decide +kernel

private def box12077_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram7_left.bind (run row12077Orientation.signs 32 0x819681a591a461a451a4a19454636532913243612130321021a953a86198a3b7a1b743a6b194a1948193b18391838163b130b084617476b3b063403161306398a9b797ba93b8a9b7b3a793b697baa9b7a3b7b3a743a6a68474ba84b9a9b8a6b8a3b8b4a8))).map Grid.toRows)
private def box12077_3_gram8_run0 : Option (Grid 12) := box12077_3_gram8_run0Rows.map Grid.ofRows
private theorem box12077_3_gram8_run0_eq : (box12077_3_gram7_left.bind (run row12077Orientation.signs 32 0x819681a591a461a451a4a19454636532913243612130321021a953a86198a3b7a1b743a6b194a1948193b18391838163b130b084617476b3b063403161306398a9b797ba93b8a9b7b3a793b697baa9b7a3b7b3a743a6a68474ba84b9a9b8a6b8a3b8b4a8)) = box12077_3_gram8_run0 := by decide +kernel

private def box12077_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram8_run0.bind (run row12077Orientation.signs 18 0x819681a591a461a451a4a19454636532913243612130321021a953a86198a3b7a1b743a6))).map Grid.toRows)
private def box12077_3_gram8_run32 : Option (Grid 12) := box12077_3_gram8_run32Rows.map Grid.ofRows
private theorem box12077_3_gram8_run32_eq : (box12077_3_gram8_run0.bind (run row12077Orientation.signs 18 0x819681a591a461a451a4a19454636532913243612130321021a953a86198a3b7a1b743a6)) = box12077_3_gram8_run32 := by decide +kernel

private theorem box12077_3_gram8_run : box12077_3_gram7_left.bind (run row12077Orientation.signs 50 0x819681a591a461a451a4a19454636532913243612130321021a953a86198a3b7a1b743a6b194a1948193b18391838163b130b084617476b3b063403161306398a9b797ba93b8a9b7b3a793b697baa9b7a3b7b3a743a6a68474ba84b9a9b8a6b8a3b8b4a8) = box12077_3_gram8_run32 :=
  run_from_eq row12077Orientation.signs 32 18 0x819681a591a461a451a4a19454636532913243612130321021a953a86198a3b7a1b743a6b194a1948193b18391838163b130b084617476b3b063403161306398a9b797ba93b8a9b7b3a793b697baa9b7a3b7b3a743a6a68474ba84b9a9b8a6b8a3b8b4a8 box12077_3_gram8_run0_eq (box12077_3_gram8_run32_eq)

def box12077_3_gram8 : Tree 12 := .close 50 0x819681a591a461a451a4a19454636532913243612130321021a953a86198a3b7a1b743a6b194a1948193b18391838163b130b084617476b3b063403161306398a9b797ba93b8a9b7b3a793b697baa9b7a3b7b3a743a6a68474ba84b9a9b8a6b8a3b8b4a8
private theorem box12077_3_gram8_checked : box12077_3_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram8_run (by decide +kernel)

private def box12077_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram7_right.bind (run row12077Orientation.signs 15 0xa098a9b7972121303210219732a6a68565a372a9a6b853a897baa6b9a9b8))).map Grid.toRows)
private def box12077_3_gram9_run0 : Option (Grid 12) := box12077_3_gram9_run0Rows.map Grid.ofRows
private theorem box12077_3_gram9_run0_eq : (box12077_3_gram7_right.bind (run row12077Orientation.signs 15 0xa098a9b7972121303210219732a6a68565a372a9a6b853a897baa6b9a9b8)) = box12077_3_gram9_run0 := by decide +kernel

private theorem box12077_3_gram9_run : box12077_3_gram7_right.bind (run row12077Orientation.signs 15 0xa098a9b7972121303210219732a6a68565a372a9a6b853a897baa6b9a9b8) = box12077_3_gram9_run0 :=
  box12077_3_gram9_run0_eq

def box12077_3_gram9 : Tree 12 := .close 15 0xa098a9b7972121303210219732a6a68565a372a9a6b853a897baa6b9a9b8
private theorem box12077_3_gram9_checked : box12077_3_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram9_run (by decide +kernel)

def box12077_3_gram7 : Tree 12 := .split 1 0x84a6 10 11 (-181710956565045) box12077_3_gram8 box12077_3_gram9
private theorem box12077_3_gram7_checked : box12077_3_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_3_gram7_run box12077_3_gram7_left_eq box12077_3_gram7_right_eq box12077_3_gram8_checked box12077_3_gram9_checked

def box12077_3_gram5 : Tree 12 := .split 3 0xa6b8a3b7b3a7 8 10 (-134601616162645) box12077_3_gram6 box12077_3_gram7
private theorem box12077_3_gram5_checked : box12077_3_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram5_run box12077_3_gram5_left_eq box12077_3_gram5_right_eq box12077_3_gram6_checked box12077_3_gram7_checked

private def box12077_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_3_gram10_run0 : Option (Grid 12) := box12077_3_gram10_run0Rows.map Grid.ofRows
private theorem box12077_3_gram10_run0_eq : (box12077_3_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_3_gram10_run0 := by decide +kernel

private theorem box12077_3_gram10_run : box12077_3_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_3_gram10_run0 :=
  box12077_3_gram10_run0_eq

private def box12077_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram10_run0 0 0 8 10 (-134601616162645) false).map Grid.toRows)
private def box12077_3_gram10_left : Option (Grid 12) := box12077_3_gram10_leftRows.map Grid.ofRows
private theorem box12077_3_gram10_left_eq : splitChild? row12077Orientation.signs box12077_3_gram10_run0 0 0 8 10 (-134601616162645) false = box12077_3_gram10_left := by decide +kernel

private def box12077_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram10_run0 0 0 8 10 (-134601616162645) true).map Grid.toRows)
private def box12077_3_gram10_right : Option (Grid 12) := box12077_3_gram10_rightRows.map Grid.ofRows
private theorem box12077_3_gram10_right_eq : splitChild? row12077Orientation.signs box12077_3_gram10_run0 0 0 8 10 (-134601616162645) true = box12077_3_gram10_right := by decide +kernel

private def box12077_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram10_left.bind (run row12077Orientation.signs 29 0x10a3a192a362913232412130329892b682b643a642a6a68591a26582b2a8639882b6b28693b8b2a893b682b6a6b9a9b8b2a8b3a782a5a385a285))).map Grid.toRows)
private def box12077_3_gram11_run0 : Option (Grid 12) := box12077_3_gram11_run0Rows.map Grid.ofRows
private theorem box12077_3_gram11_run0_eq : (box12077_3_gram10_left.bind (run row12077Orientation.signs 29 0x10a3a192a362913232412130329892b682b643a642a6a68591a26582b2a8639882b6b28693b8b2a893b682b6a6b9a9b8b2a8b3a782a5a385a285)) = box12077_3_gram11_run0 := by decide +kernel

private theorem box12077_3_gram11_run : box12077_3_gram10_left.bind (run row12077Orientation.signs 29 0x10a3a192a362913232412130329892b682b643a642a6a68591a26582b2a8639882b6b28693b8b2a893b682b6a6b9a9b8b2a8b3a782a5a385a285) = box12077_3_gram11_run0 :=
  box12077_3_gram11_run0_eq

def box12077_3_gram11 : Tree 12 := .close 29 0x10a3a192a362913232412130329892b682b643a642a6a68591a26582b2a8639882b6b28693b8b2a893b682b6a6b9a9b8b2a8b3a782a5a385a285
private theorem box12077_3_gram11_checked : box12077_3_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram11_run (by decide +kernel)

private def box12077_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram10_right.bind (run row12077Orientation.signs 7 0xb8a6ba86a685658282a6a6b8a685))).map Grid.toRows)
private def box12077_3_gram12_run0 : Option (Grid 12) := box12077_3_gram12_run0Rows.map Grid.ofRows
private theorem box12077_3_gram12_run0_eq : (box12077_3_gram10_right.bind (run row12077Orientation.signs 7 0xb8a6ba86a685658282a6a6b8a685)) = box12077_3_gram12_run0 := by decide +kernel

private theorem box12077_3_gram12_run : box12077_3_gram10_right.bind (run row12077Orientation.signs 7 0xb8a6ba86a685658282a6a6b8a685) = box12077_3_gram12_run0 :=
  box12077_3_gram12_run0_eq

def box12077_3_gram12 : Tree 12 := .close 7 0xb8a6ba86a685658282a6a6b8a685
private theorem box12077_3_gram12_checked : box12077_3_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram12_run (by decide +kernel)

def box12077_3_gram10 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-134601616162645) box12077_3_gram11 box12077_3_gram12
private theorem box12077_3_gram10_checked : box12077_3_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box12077_3_gram10_run box12077_3_gram10_left_eq box12077_3_gram10_right_eq box12077_3_gram11_checked box12077_3_gram12_checked

def box12077_3_gram4 : Tree 12 := .split 2 0xa385a285 10 11 (-158156286363845) box12077_3_gram5 box12077_3_gram10
private theorem box12077_3_gram4_checked : box12077_3_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_3_gram4_run box12077_3_gram4_left_eq box12077_3_gram4_right_eq box12077_3_gram5_checked box12077_3_gram10_checked

def box12077_3_gram2 : Tree 12 := .split 1 0xa3b7 8 10 (-158156286363845) box12077_3_gram3 box12077_3_gram4
private theorem box12077_3_gram2_checked : box12077_3_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram2_run box12077_3_gram2_left_eq box12077_3_gram2_right_eq box12077_3_gram3_checked box12077_3_gram4_checked

private def box12077_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram1_right.bind (run row12077Orientation.signs 31 0xa098a9b6ba96a8b5a685a9b2ba92b5926582a8b9a6b9a2b9b2a992b682b6b586b286a295ba85b5926582b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8))).map Grid.toRows)
private def box12077_3_gram13_run0 : Option (Grid 12) := box12077_3_gram13_run0Rows.map Grid.ofRows
private theorem box12077_3_gram13_run0_eq : (box12077_3_gram1_right.bind (run row12077Orientation.signs 31 0xa098a9b6ba96a8b5a685a9b2ba92b5926582a8b9a6b9a2b9b2a992b682b6b586b286a295ba85b5926582b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8)) = box12077_3_gram13_run0 := by decide +kernel

private theorem box12077_3_gram13_run : box12077_3_gram1_right.bind (run row12077Orientation.signs 31 0xa098a9b6ba96a8b5a685a9b2ba92b5926582a8b9a6b9a2b9b2a992b682b6b586b286a295ba85b5926582b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8) = box12077_3_gram13_run0 :=
  box12077_3_gram13_run0_eq

def box12077_3_gram13 : Tree 12 := .close 31 0xa098a9b6ba96a8b5a685a9b2ba92b5926582a8b9a6b9a2b9b2a992b682b6b586b286a295ba85b5926582b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8
private theorem box12077_3_gram13_checked : box12077_3_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram13_run (by decide +kernel)

def box12077_3_gram1 : Tree 12 := .split 1 0xa285 10 11 (-111046945961444) box12077_3_gram2 box12077_3_gram13
theorem box12077_3_gram1_checked : box12077_3_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram1_run box12077_3_gram1_left_eq box12077_3_gram1_right_eq box12077_3_gram2_checked box12077_3_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
