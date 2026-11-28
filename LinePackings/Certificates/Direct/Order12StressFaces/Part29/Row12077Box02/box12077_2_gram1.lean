module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box02.Bounds

/-! # Gram checks for row 12077 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram0_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_2_gram1_run0 : Option (Grid 12) := box12077_2_gram1_run0Rows.map Grid.ofRows
private theorem box12077_2_gram1_run0_eq : (box12077_2_gram0_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_2_gram1_run0 := by decide +kernel

private theorem box12077_2_gram1_run : box12077_2_gram0_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_2_gram1_run0 :=
  box12077_2_gram1_run0_eq

private def box12077_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram1_run0 0 0 10 11 (-110324860391599) false).map Grid.toRows)
private def box12077_2_gram1_left : Option (Grid 12) := box12077_2_gram1_leftRows.map Grid.ofRows
private theorem box12077_2_gram1_left_eq : splitChild? row12077Orientation.signs box12077_2_gram1_run0 0 0 10 11 (-110324860391599) false = box12077_2_gram1_left := by decide +kernel

private def box12077_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram1_run0 0 0 10 11 (-110324860391599) true).map Grid.toRows)
private def box12077_2_gram1_right : Option (Grid 12) := box12077_2_gram1_rightRows.map Grid.ofRows
private theorem box12077_2_gram1_right_eq : splitChild? row12077Orientation.signs box12077_2_gram1_run0 0 0 10 11 (-110324860391599) true = box12077_2_gram1_right := by decide +kernel

private def box12077_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12077_2_gram2_run0 : Option (Grid 12) := box12077_2_gram2_run0Rows.map Grid.ofRows
private theorem box12077_2_gram2_run0_eq : (box12077_2_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_2_gram2_run0 := by decide +kernel

private theorem box12077_2_gram2_run : box12077_2_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_2_gram2_run0 :=
  box12077_2_gram2_run0_eq

private def box12077_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram2_run0 0 0 8 10 (-157610525625456) false).map Grid.toRows)
private def box12077_2_gram2_left : Option (Grid 12) := box12077_2_gram2_leftRows.map Grid.ofRows
private theorem box12077_2_gram2_left_eq : splitChild? row12077Orientation.signs box12077_2_gram2_run0 0 0 8 10 (-157610525625456) false = box12077_2_gram2_left := by decide +kernel

private def box12077_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram2_run0 0 0 8 10 (-157610525625456) true).map Grid.toRows)
private def box12077_2_gram2_right : Option (Grid 12) := box12077_2_gram2_rightRows.map Grid.ofRows
private theorem box12077_2_gram2_right_eq : splitChild? row12077Orientation.signs box12077_2_gram2_run0 0 0 8 10 (-157610525625456) true = box12077_2_gram2_right := by decide +kernel

private def box12077_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram2_left.bind (run row12077Orientation.signs 32 0x312021a9a1b792b632a6a285b194a68482b3b463b263a163a362913243613241613021304320321042a921a9639843983298619860848193a163816384a291a2603240313260613093b843b86398b3a793b643a6b286428682a5a685a385a285a6846084a16384a26582613042a9a6b863b8b4a853a8b3a7428684a582a5a295a985a385a684))).map Grid.toRows)
private def box12077_2_gram3_run0 : Option (Grid 12) := box12077_2_gram3_run0Rows.map Grid.ofRows
private theorem box12077_2_gram3_run0_eq : (box12077_2_gram2_left.bind (run row12077Orientation.signs 32 0x312021a9a1b792b632a6a285b194a68482b3b463b263a163a362913243613241613021304320321042a921a9639843983298619860848193a163816384a291a2603240313260613093b843b86398b3a793b643a6b286428682a5a685a385a285a6846084a16384a26582613042a9a6b863b8b4a853a8b3a7428684a582a5a295a985a385a684)) = box12077_2_gram3_run0 := by decide +kernel

private def box12077_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram3_run0.bind (run row12077Orientation.signs 32 0x312021a9a1b792b632a6a285b194a68482b3b463b263a163a362913243613241613021304320321042a921a9639843983298619860848193a163816384a291a2603240313260))).map Grid.toRows)
private def box12077_2_gram3_run32 : Option (Grid 12) := box12077_2_gram3_run32Rows.map Grid.ofRows
private theorem box12077_2_gram3_run32_eq : (box12077_2_gram3_run0.bind (run row12077Orientation.signs 32 0x312021a9a1b792b632a6a285b194a68482b3b463b263a163a362913243613241613021304320321042a921a9639843983298619860848193a163816384a291a2603240313260)) = box12077_2_gram3_run32 := by decide +kernel

private def box12077_2_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram3_run32.bind (run row12077Orientation.signs 3 0x312021a9a1b7))).map Grid.toRows)
private def box12077_2_gram3_run64 : Option (Grid 12) := box12077_2_gram3_run64Rows.map Grid.ofRows
private theorem box12077_2_gram3_run64_eq : (box12077_2_gram3_run32.bind (run row12077Orientation.signs 3 0x312021a9a1b7)) = box12077_2_gram3_run64 := by decide +kernel

private theorem box12077_2_gram3_run : box12077_2_gram2_left.bind (run row12077Orientation.signs 67 0x312021a9a1b792b632a6a285b194a68482b3b463b263a163a362913243613241613021304320321042a921a9639843983298619860848193a163816384a291a2603240313260613093b843b86398b3a793b643a6b286428682a5a685a385a285a6846084a16384a26582613042a9a6b863b8b4a853a8b3a7428684a582a5a295a985a385a684) = box12077_2_gram3_run64 :=
  run_from_eq row12077Orientation.signs 32 35 0x312021a9a1b792b632a6a285b194a68482b3b463b263a163a362913243613241613021304320321042a921a9639843983298619860848193a163816384a291a2603240313260613093b843b86398b3a793b643a6b286428682a5a685a385a285a6846084a16384a26582613042a9a6b863b8b4a853a8b3a7428684a582a5a295a985a385a684 box12077_2_gram3_run0_eq (run_from_eq row12077Orientation.signs 32 3 0x312021a9a1b792b632a6a285b194a68482b3b463b263a163a362913243613241613021304320321042a921a9639843983298619860848193a163816384a291a2603240313260 box12077_2_gram3_run32_eq (box12077_2_gram3_run64_eq))

def box12077_2_gram3 : Tree 12 := .close 67 0x312021a9a1b792b632a6a285b194a68482b3b463b263a163a362913243613241613021304320321042a921a9639843983298619860848193a163816384a291a2603240313260613093b843b86398b3a793b643a6b286428682a5a685a385a285a6846084a16384a26582613042a9a6b863b8b4a853a8b3a7428684a582a5a295a985a385a684
private theorem box12077_2_gram3_checked : box12077_2_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box12077_2_gram3_run (by decide +kernel)

private def box12077_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram2_right.bind (run row12077Orientation.signs 2 0xa385a285))).map Grid.toRows)
private def box12077_2_gram4_run0 : Option (Grid 12) := box12077_2_gram4_run0Rows.map Grid.ofRows
private theorem box12077_2_gram4_run0_eq : (box12077_2_gram2_right.bind (run row12077Orientation.signs 2 0xa385a285)) = box12077_2_gram4_run0 := by decide +kernel

private theorem box12077_2_gram4_run : box12077_2_gram2_right.bind (run row12077Orientation.signs 2 0xa385a285) = box12077_2_gram4_run0 :=
  box12077_2_gram4_run0_eq

private def box12077_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram4_run0 0 0 10 11 (-157610525625456) false).map Grid.toRows)
private def box12077_2_gram4_left : Option (Grid 12) := box12077_2_gram4_leftRows.map Grid.ofRows
private theorem box12077_2_gram4_left_eq : splitChild? row12077Orientation.signs box12077_2_gram4_run0 0 0 10 11 (-157610525625456) false = box12077_2_gram4_left := by decide +kernel

private def box12077_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram4_run0 0 0 10 11 (-157610525625456) true).map Grid.toRows)
private def box12077_2_gram4_right : Option (Grid 12) := box12077_2_gram4_rightRows.map Grid.ofRows
private theorem box12077_2_gram4_right_eq : splitChild? row12077Orientation.signs box12077_2_gram4_run0 0 0 10 11 (-157610525625456) true = box12077_2_gram4_right := by decide +kernel

private def box12077_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram4_left.bind (run row12077Orientation.signs 3 0xa6b8a3b7b3a7))).map Grid.toRows)
private def box12077_2_gram5_run0 : Option (Grid 12) := box12077_2_gram5_run0Rows.map Grid.ofRows
private theorem box12077_2_gram5_run0_eq : (box12077_2_gram4_left.bind (run row12077Orientation.signs 3 0xa6b8a3b7b3a7)) = box12077_2_gram5_run0 := by decide +kernel

private theorem box12077_2_gram5_run : box12077_2_gram4_left.bind (run row12077Orientation.signs 3 0xa6b8a3b7b3a7) = box12077_2_gram5_run0 :=
  box12077_2_gram5_run0_eq

private def box12077_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram5_run0 0 0 8 10 (-133967693008528) false).map Grid.toRows)
private def box12077_2_gram5_left : Option (Grid 12) := box12077_2_gram5_leftRows.map Grid.ofRows
private theorem box12077_2_gram5_left_eq : splitChild? row12077Orientation.signs box12077_2_gram5_run0 0 0 8 10 (-133967693008528) false = box12077_2_gram5_left := by decide +kernel

private def box12077_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram5_run0 0 0 8 10 (-133967693008528) true).map Grid.toRows)
private def box12077_2_gram5_right : Option (Grid 12) := box12077_2_gram5_rightRows.map Grid.ofRows
private theorem box12077_2_gram5_right_eq : splitChild? row12077Orientation.signs box12077_2_gram5_run0 0 0 8 10 (-133967693008528) true = box12077_2_gram5_right := by decide +kernel

private def box12077_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram5_left.bind (run row12077Orientation.signs 29 0x406360323241403121306320432043b8b3a732a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684))).map Grid.toRows)
private def box12077_2_gram6_run0 : Option (Grid 12) := box12077_2_gram6_run0Rows.map Grid.ofRows
private theorem box12077_2_gram6_run0_eq : (box12077_2_gram5_left.bind (run row12077Orientation.signs 29 0x406360323241403121306320432043b8b3a732a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684)) = box12077_2_gram6_run0 := by decide +kernel

private theorem box12077_2_gram6_run : box12077_2_gram5_left.bind (run row12077Orientation.signs 29 0x406360323241403121306320432043b8b3a732a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684) = box12077_2_gram6_run0 :=
  box12077_2_gram6_run0_eq

def box12077_2_gram6 : Tree 12 := .close 29 0x406360323241403121306320432043b8b3a732a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684
private theorem box12077_2_gram6_checked : box12077_2_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_2_gram6_run (by decide +kernel)

private def box12077_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram5_right.bind (run row12077Orientation.signs 1 0x84a6))).map Grid.toRows)
private def box12077_2_gram7_run0 : Option (Grid 12) := box12077_2_gram7_run0Rows.map Grid.ofRows
private theorem box12077_2_gram7_run0_eq : (box12077_2_gram5_right.bind (run row12077Orientation.signs 1 0x84a6)) = box12077_2_gram7_run0 := by decide +kernel

private theorem box12077_2_gram7_run : box12077_2_gram5_right.bind (run row12077Orientation.signs 1 0x84a6) = box12077_2_gram7_run0 :=
  box12077_2_gram7_run0_eq

private def box12077_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram7_run0 0 0 10 11 (-181253358242384) false).map Grid.toRows)
private def box12077_2_gram7_left : Option (Grid 12) := box12077_2_gram7_leftRows.map Grid.ofRows
private theorem box12077_2_gram7_left_eq : splitChild? row12077Orientation.signs box12077_2_gram7_run0 0 0 10 11 (-181253358242384) false = box12077_2_gram7_left := by decide +kernel

private def box12077_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram7_run0 0 0 10 11 (-181253358242384) true).map Grid.toRows)
private def box12077_2_gram7_right : Option (Grid 12) := box12077_2_gram7_rightRows.map Grid.ofRows
private theorem box12077_2_gram7_right_eq : splitChild? row12077Orientation.signs box12077_2_gram7_run0 0 0 10 11 (-181253358242384) true = box12077_2_gram7_right := by decide +kernel

private def box12077_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram7_left.bind (run row12077Orientation.signs 15 0x97bab1733260a9b7a3b7b3a7608497ba74ba84b9a9b8a6b8a3b8b4a8a9b7))).map Grid.toRows)
private def box12077_2_gram8_run0 : Option (Grid 12) := box12077_2_gram8_run0Rows.map Grid.ofRows
private theorem box12077_2_gram8_run0_eq : (box12077_2_gram7_left.bind (run row12077Orientation.signs 15 0x97bab1733260a9b7a3b7b3a7608497ba74ba84b9a9b8a6b8a3b8b4a8a9b7)) = box12077_2_gram8_run0 := by decide +kernel

private theorem box12077_2_gram8_run : box12077_2_gram7_left.bind (run row12077Orientation.signs 15 0x97bab1733260a9b7a3b7b3a7608497ba74ba84b9a9b8a6b8a3b8b4a8a9b7) = box12077_2_gram8_run0 :=
  box12077_2_gram8_run0_eq

private def box12077_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram8_run0 0 0 8 10 (-122146276700064) false).map Grid.toRows)
private def box12077_2_gram8_left : Option (Grid 12) := box12077_2_gram8_leftRows.map Grid.ofRows
private theorem box12077_2_gram8_left_eq : splitChild? row12077Orientation.signs box12077_2_gram8_run0 0 0 8 10 (-122146276700064) false = box12077_2_gram8_left := by decide +kernel

private def box12077_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram8_run0 0 0 8 10 (-122146276700064) true).map Grid.toRows)
private def box12077_2_gram8_right : Option (Grid 12) := box12077_2_gram8_rightRows.map Grid.ofRows
private theorem box12077_2_gram8_right_eq : splitChild? row12077Orientation.signs box12077_2_gram8_run0 0 0 8 10 (-122146276700064) true = box12077_2_gram8_right := by decide +kernel

private def box12077_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram8_left.bind (run row12077Orientation.signs 30 0x506360535362506265326032324121306320432065a853a8a3b7b3a742863295a68460846583403184b9a3b8b4a853a8a3b7b3a743a682a5a385a684))).map Grid.toRows)
private def box12077_2_gram9_run0 : Option (Grid 12) := box12077_2_gram9_run0Rows.map Grid.ofRows
private theorem box12077_2_gram9_run0_eq : (box12077_2_gram8_left.bind (run row12077Orientation.signs 30 0x506360535362506265326032324121306320432065a853a8a3b7b3a742863295a68460846583403184b9a3b8b4a853a8a3b7b3a743a682a5a385a684)) = box12077_2_gram9_run0 := by decide +kernel

private theorem box12077_2_gram9_run : box12077_2_gram8_left.bind (run row12077Orientation.signs 30 0x506360535362506265326032324121306320432065a853a8a3b7b3a742863295a68460846583403184b9a3b8b4a853a8a3b7b3a743a682a5a385a684) = box12077_2_gram9_run0 :=
  box12077_2_gram9_run0_eq

def box12077_2_gram9 : Tree 12 := .close 30 0x506360535362506265326032324121306320432065a853a8a3b7b3a742863295a68460846583403184b9a3b8b4a853a8a3b7b3a743a682a5a385a684
private theorem box12077_2_gram9_checked : box12077_2_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box12077_2_gram9_run (by decide +kernel)

private def box12077_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram8_right.bind (run row12077Orientation.signs 19 0xa1b7b1a7b194a194719491a221303210a197219732959385a194917297bab4a972a9a9b853a8))).map Grid.toRows)
private def box12077_2_gram10_run0 : Option (Grid 12) := box12077_2_gram10_run0Rows.map Grid.ofRows
private theorem box12077_2_gram10_run0_eq : (box12077_2_gram8_right.bind (run row12077Orientation.signs 19 0xa1b7b1a7b194a194719491a221303210a197219732959385a194917297bab4a972a9a9b853a8)) = box12077_2_gram10_run0 := by decide +kernel

private theorem box12077_2_gram10_run : box12077_2_gram8_right.bind (run row12077Orientation.signs 19 0xa1b7b1a7b194a194719491a221303210a197219732959385a194917297bab4a972a9a9b853a8) = box12077_2_gram10_run0 :=
  box12077_2_gram10_run0_eq

def box12077_2_gram10 : Tree 12 := .close 19 0xa1b7b1a7b194a194719491a221303210a197219732959385a194917297bab4a972a9a9b853a8
private theorem box12077_2_gram10_checked : box12077_2_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram10_run (by decide +kernel)

def box12077_2_gram8 : Tree 12 := .split 15 0x97bab1733260a9b7a3b7b3a7608497ba74ba84b9a9b8a6b8a3b8b4a8a9b7 8 10 (-122146276700064) box12077_2_gram9 box12077_2_gram10
private theorem box12077_2_gram8_checked : box12077_2_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram8_run box12077_2_gram8_left_eq box12077_2_gram8_right_eq box12077_2_gram9_checked box12077_2_gram10_checked

private def box12077_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram7_right.bind (run row12077Orientation.signs 18 0x3041402121303210219743a642a632a6a68565a372a9a6b853a897baa6b9a9b8a3b7b3a7))).map Grid.toRows)
private def box12077_2_gram11_run0 : Option (Grid 12) := box12077_2_gram11_run0Rows.map Grid.ofRows
private theorem box12077_2_gram11_run0_eq : (box12077_2_gram7_right.bind (run row12077Orientation.signs 18 0x3041402121303210219743a642a632a6a68565a372a9a6b853a897baa6b9a9b8a3b7b3a7)) = box12077_2_gram11_run0 := by decide +kernel

private theorem box12077_2_gram11_run : box12077_2_gram7_right.bind (run row12077Orientation.signs 18 0x3041402121303210219743a642a632a6a68565a372a9a6b853a897baa6b9a9b8a3b7b3a7) = box12077_2_gram11_run0 :=
  box12077_2_gram11_run0_eq

def box12077_2_gram11 : Tree 12 := .close 18 0x3041402121303210219743a642a632a6a68565a372a9a6b853a897baa6b9a9b8a3b7b3a7
private theorem box12077_2_gram11_checked : box12077_2_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram11_run (by decide +kernel)

def box12077_2_gram7 : Tree 12 := .split 1 0x84a6 10 11 (-181253358242384) box12077_2_gram8 box12077_2_gram11
private theorem box12077_2_gram7_checked : box12077_2_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_2_gram7_run box12077_2_gram7_left_eq box12077_2_gram7_right_eq box12077_2_gram8_checked box12077_2_gram11_checked

def box12077_2_gram5 : Tree 12 := .split 3 0xa6b8a3b7b3a7 8 10 (-133967693008528) box12077_2_gram6 box12077_2_gram7
private theorem box12077_2_gram5_checked : box12077_2_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram5_run box12077_2_gram5_left_eq box12077_2_gram5_right_eq box12077_2_gram6_checked box12077_2_gram7_checked

private def box12077_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_2_gram12_run0 : Option (Grid 12) := box12077_2_gram12_run0Rows.map Grid.ofRows
private theorem box12077_2_gram12_run0_eq : (box12077_2_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_2_gram12_run0 := by decide +kernel

private theorem box12077_2_gram12_run : box12077_2_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_2_gram12_run0 :=
  box12077_2_gram12_run0_eq

private def box12077_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram12_run0 0 0 8 10 (-133967693008528) false).map Grid.toRows)
private def box12077_2_gram12_left : Option (Grid 12) := box12077_2_gram12_leftRows.map Grid.ofRows
private theorem box12077_2_gram12_left_eq : splitChild? row12077Orientation.signs box12077_2_gram12_run0 0 0 8 10 (-133967693008528) false = box12077_2_gram12_left := by decide +kernel

private def box12077_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram12_run0 0 0 8 10 (-133967693008528) true).map Grid.toRows)
private def box12077_2_gram12_right : Option (Grid 12) := box12077_2_gram12_rightRows.map Grid.ofRows
private theorem box12077_2_gram12_right_eq : splitChild? row12077Orientation.signs box12077_2_gram12_run0 0 0 8 10 (-133967693008528) true = box12077_2_gram12_right := by decide +kernel

private def box12077_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram12_left.bind (run row12077Orientation.signs 32 0xa194a16461a3a163a192a3629132324121306398329892b682b643a642a6b286a68591a26582326093b8b2a8a1b793b682b66084b173a6b9a9b8b2a8b3a784a682a5a685a385a285))).map Grid.toRows)
private def box12077_2_gram13_run0 : Option (Grid 12) := box12077_2_gram13_run0Rows.map Grid.ofRows
private theorem box12077_2_gram13_run0_eq : (box12077_2_gram12_left.bind (run row12077Orientation.signs 32 0xa194a16461a3a163a192a3629132324121306398329892b682b643a642a6b286a68591a26582326093b8b2a8a1b793b682b66084b173a6b9a9b8b2a8b3a784a682a5a685a385a285)) = box12077_2_gram13_run0 := by decide +kernel

private def box12077_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram13_run0.bind (run row12077Orientation.signs 4 0xa194a16461a3a163))).map Grid.toRows)
private def box12077_2_gram13_run32 : Option (Grid 12) := box12077_2_gram13_run32Rows.map Grid.ofRows
private theorem box12077_2_gram13_run32_eq : (box12077_2_gram13_run0.bind (run row12077Orientation.signs 4 0xa194a16461a3a163)) = box12077_2_gram13_run32 := by decide +kernel

private theorem box12077_2_gram13_run : box12077_2_gram12_left.bind (run row12077Orientation.signs 36 0xa194a16461a3a163a192a3629132324121306398329892b682b643a642a6b286a68591a26582326093b8b2a8a1b793b682b66084b173a6b9a9b8b2a8b3a784a682a5a685a385a285) = box12077_2_gram13_run32 :=
  run_from_eq row12077Orientation.signs 32 4 0xa194a16461a3a163a192a3629132324121306398329892b682b643a642a6b286a68591a26582326093b8b2a8a1b793b682b66084b173a6b9a9b8b2a8b3a784a682a5a685a385a285 box12077_2_gram13_run0_eq (box12077_2_gram13_run32_eq)

def box12077_2_gram13 : Tree 12 := .close 36 0xa194a16461a3a163a192a3629132324121306398329892b682b643a642a6b286a68591a26582326093b8b2a8a1b793b682b66084b173a6b9a9b8b2a8b3a784a682a5a685a385a285
private theorem box12077_2_gram13_checked : box12077_2_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box12077_2_gram13_run (by decide +kernel)

private def box12077_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram12_right.bind (run row12077Orientation.signs 7 0xb8a6ba86a685658282a6a6b8a685))).map Grid.toRows)
private def box12077_2_gram14_run0 : Option (Grid 12) := box12077_2_gram14_run0Rows.map Grid.ofRows
private theorem box12077_2_gram14_run0_eq : (box12077_2_gram12_right.bind (run row12077Orientation.signs 7 0xb8a6ba86a685658282a6a6b8a685)) = box12077_2_gram14_run0 := by decide +kernel

private theorem box12077_2_gram14_run : box12077_2_gram12_right.bind (run row12077Orientation.signs 7 0xb8a6ba86a685658282a6a6b8a685) = box12077_2_gram14_run0 :=
  box12077_2_gram14_run0_eq

def box12077_2_gram14 : Tree 12 := .close 7 0xb8a6ba86a685658282a6a6b8a685
private theorem box12077_2_gram14_checked : box12077_2_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram14_run (by decide +kernel)

def box12077_2_gram12 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-133967693008528) box12077_2_gram13 box12077_2_gram14
private theorem box12077_2_gram12_checked : box12077_2_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box12077_2_gram12_run box12077_2_gram12_left_eq box12077_2_gram12_right_eq box12077_2_gram13_checked box12077_2_gram14_checked

def box12077_2_gram4 : Tree 12 := .split 2 0xa385a285 10 11 (-157610525625456) box12077_2_gram5 box12077_2_gram12
private theorem box12077_2_gram4_checked : box12077_2_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_2_gram4_run box12077_2_gram4_left_eq box12077_2_gram4_right_eq box12077_2_gram5_checked box12077_2_gram12_checked

def box12077_2_gram2 : Tree 12 := .split 1 0xa3b7 8 10 (-157610525625456) box12077_2_gram3 box12077_2_gram4
private theorem box12077_2_gram2_checked : box12077_2_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram2_run box12077_2_gram2_left_eq box12077_2_gram2_right_eq box12077_2_gram3_checked box12077_2_gram4_checked

private def box12077_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram1_right.bind (run row12077Orientation.signs 29 0x62a565a26582a65282baa8b9a6b9a2b9a9b8a9b6b2869286a8b5ba85a685b5926582a8b9a6b9b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8))).map Grid.toRows)
private def box12077_2_gram15_run0 : Option (Grid 12) := box12077_2_gram15_run0Rows.map Grid.ofRows
private theorem box12077_2_gram15_run0_eq : (box12077_2_gram1_right.bind (run row12077Orientation.signs 29 0x62a565a26582a65282baa8b9a6b9a2b9a9b8a9b6b2869286a8b5ba85a685b5926582a8b9a6b9b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8)) = box12077_2_gram15_run0 := by decide +kernel

private theorem box12077_2_gram15_run : box12077_2_gram1_right.bind (run row12077Orientation.signs 29 0x62a565a26582a65282baa8b9a6b9a2b9a9b8a9b6b2869286a8b5ba85a685b5926582a8b9a6b9b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8) = box12077_2_gram15_run0 :=
  box12077_2_gram15_run0_eq

def box12077_2_gram15 : Tree 12 := .close 29 0x62a565a26582a65282baa8b9a6b9a2b9a9b8a9b6b2869286a8b5ba85a685b5926582a8b9a6b9b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8
private theorem box12077_2_gram15_checked : box12077_2_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram15_run (by decide +kernel)

def box12077_2_gram1 : Tree 12 := .split 1 0xa285 10 11 (-110324860391599) box12077_2_gram2 box12077_2_gram15
theorem box12077_2_gram1_checked : box12077_2_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram1_run box12077_2_gram1_left_eq box12077_2_gram1_right_eq box12077_2_gram2_checked box12077_2_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
