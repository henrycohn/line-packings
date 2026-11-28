module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.Bounds

/-! # Gram checks for row 12077 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram0_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_8_gram1_run0 : Option (Grid 12) := box12077_8_gram1_run0Rows.map Grid.ofRows
private theorem box12077_8_gram1_run0_eq : (box12077_8_gram0_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_8_gram1_run0 := by decide +kernel

private theorem box12077_8_gram1_run : box12077_8_gram0_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_8_gram1_run0 :=
  box12077_8_gram1_run0_eq

private def box12077_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram1_run0 0 0 10 11 (-114671920349500) false).map Grid.toRows)
private def box12077_8_gram1_left : Option (Grid 12) := box12077_8_gram1_leftRows.map Grid.ofRows
private theorem box12077_8_gram1_left_eq : splitChild? row12077Orientation.signs box12077_8_gram1_run0 0 0 10 11 (-114671920349500) false = box12077_8_gram1_left := by decide +kernel

private def box12077_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram1_run0 0 0 10 11 (-114671920349500) true).map Grid.toRows)
private def box12077_8_gram1_right : Option (Grid 12) := box12077_8_gram1_rightRows.map Grid.ofRows
private theorem box12077_8_gram1_right_eq : splitChild? row12077Orientation.signs box12077_8_gram1_run0 0 0 10 11 (-114671920349500) true = box12077_8_gram1_right := by decide +kernel

private def box12077_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12077_8_gram2_run0 : Option (Grid 12) := box12077_8_gram2_run0Rows.map Grid.ofRows
private theorem box12077_8_gram2_run0_eq : (box12077_8_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_8_gram2_run0 := by decide +kernel

private theorem box12077_8_gram2_run : box12077_8_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_8_gram2_run0 :=
  box12077_8_gram2_run0_eq

private def box12077_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram2_run0 0 0 8 10 (-160892363325204) false).map Grid.toRows)
private def box12077_8_gram2_left : Option (Grid 12) := box12077_8_gram2_leftRows.map Grid.ofRows
private theorem box12077_8_gram2_left_eq : splitChild? row12077Orientation.signs box12077_8_gram2_run0 0 0 8 10 (-160892363325204) false = box12077_8_gram2_left := by decide +kernel

private def box12077_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram2_run0 0 0 8 10 (-160892363325204) true).map Grid.toRows)
private def box12077_8_gram2_right : Option (Grid 12) := box12077_8_gram2_rightRows.map Grid.ofRows
private theorem box12077_8_gram2_right_eq : splitChild? row12077Orientation.signs box12077_8_gram2_run0 0 0 8 10 (-160892363325204) true = box12077_8_gram2_right := by decide +kernel

private def box12077_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram2_left.bind (run row12077Orientation.signs 32 0x321021b8329882a5a284b26342638163b132436161302130321021a96398619832a6b286a285b19460848193a163816391a24031613093b843b86398b3a793b682a5a385a285ba84a6846084a16340316130a6b984b964b963b8b4a853a8b3a7a985a385a68484a2))).map Grid.toRows)
private def box12077_8_gram3_run0 : Option (Grid 12) := box12077_8_gram3_run0Rows.map Grid.ofRows
private theorem box12077_8_gram3_run0_eq : (box12077_8_gram2_left.bind (run row12077Orientation.signs 32 0x321021b8329882a5a284b26342638163b132436161302130321021a96398619832a6b286a285b19460848193a163816391a24031613093b843b86398b3a793b682a5a385a285ba84a6846084a16340316130a6b984b964b963b8b4a853a8b3a7a985a385a68484a2)) = box12077_8_gram3_run0 := by decide +kernel

private def box12077_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram3_run0.bind (run row12077Orientation.signs 20 0x321021b8329882a5a284b26342638163b132436161302130321021a96398619832a6b286a285b194))).map Grid.toRows)
private def box12077_8_gram3_run32 : Option (Grid 12) := box12077_8_gram3_run32Rows.map Grid.ofRows
private theorem box12077_8_gram3_run32_eq : (box12077_8_gram3_run0.bind (run row12077Orientation.signs 20 0x321021b8329882a5a284b26342638163b132436161302130321021a96398619832a6b286a285b194)) = box12077_8_gram3_run32 := by decide +kernel

private theorem box12077_8_gram3_run : box12077_8_gram2_left.bind (run row12077Orientation.signs 52 0x321021b8329882a5a284b26342638163b132436161302130321021a96398619832a6b286a285b19460848193a163816391a24031613093b843b86398b3a793b682a5a385a285ba84a6846084a16340316130a6b984b964b963b8b4a853a8b3a7a985a385a68484a2) = box12077_8_gram3_run32 :=
  run_from_eq row12077Orientation.signs 32 20 0x321021b8329882a5a284b26342638163b132436161302130321021a96398619832a6b286a285b19460848193a163816391a24031613093b843b86398b3a793b682a5a385a285ba84a6846084a16340316130a6b984b964b963b8b4a853a8b3a7a985a385a68484a2 box12077_8_gram3_run0_eq (box12077_8_gram3_run32_eq)

def box12077_8_gram3 : Tree 12 := .close 52 0x321021b8329882a5a284b26342638163b132436161302130321021a96398619832a6b286a285b19460848193a163816391a24031613093b843b86398b3a793b682a5a385a285ba84a6846084a16340316130a6b984b964b963b8b4a853a8b3a7a985a385a68484a2
private theorem box12077_8_gram3_checked : box12077_8_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram3_run (by decide +kernel)

private def box12077_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram2_right.bind (run row12077Orientation.signs 3 0x84a6a685a385))).map Grid.toRows)
private def box12077_8_gram4_run0 : Option (Grid 12) := box12077_8_gram4_run0Rows.map Grid.ofRows
private theorem box12077_8_gram4_run0_eq : (box12077_8_gram2_right.bind (run row12077Orientation.signs 3 0x84a6a685a385)) = box12077_8_gram4_run0 := by decide +kernel

private theorem box12077_8_gram4_run : box12077_8_gram2_right.bind (run row12077Orientation.signs 3 0x84a6a685a385) = box12077_8_gram4_run0 :=
  box12077_8_gram4_run0_eq

private def box12077_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram4_run0 0 0 10 11 (-160892363325204) false).map Grid.toRows)
private def box12077_8_gram4_left : Option (Grid 12) := box12077_8_gram4_leftRows.map Grid.ofRows
private theorem box12077_8_gram4_left_eq : splitChild? row12077Orientation.signs box12077_8_gram4_run0 0 0 10 11 (-160892363325204) false = box12077_8_gram4_left := by decide +kernel

private def box12077_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram4_run0 0 0 10 11 (-160892363325204) true).map Grid.toRows)
private def box12077_8_gram4_right : Option (Grid 12) := box12077_8_gram4_rightRows.map Grid.ofRows
private theorem box12077_8_gram4_right_eq : splitChild? row12077Orientation.signs box12077_8_gram4_run0 0 0 10 11 (-160892363325204) true = box12077_8_gram4_right := by decide +kernel

private def box12077_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram4_left.bind (run row12077Orientation.signs 3 0xa6b8a3b7b3a7))).map Grid.toRows)
private def box12077_8_gram5_run0 : Option (Grid 12) := box12077_8_gram5_run0Rows.map Grid.ofRows
private theorem box12077_8_gram5_run0_eq : (box12077_8_gram4_left.bind (run row12077Orientation.signs 3 0xa6b8a3b7b3a7)) = box12077_8_gram5_run0 := by decide +kernel

private theorem box12077_8_gram5_run : box12077_8_gram4_left.bind (run row12077Orientation.signs 3 0xa6b8a3b7b3a7) = box12077_8_gram5_run0 :=
  box12077_8_gram5_run0_eq

private def box12077_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram5_run0 0 0 8 10 (-137782141837352) false).map Grid.toRows)
private def box12077_8_gram5_left : Option (Grid 12) := box12077_8_gram5_leftRows.map Grid.ofRows
private theorem box12077_8_gram5_left_eq : splitChild? row12077Orientation.signs box12077_8_gram5_run0 0 0 8 10 (-137782141837352) false = box12077_8_gram5_left := by decide +kernel

private def box12077_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram5_run0 0 0 8 10 (-137782141837352) true).map Grid.toRows)
private def box12077_8_gram5_right : Option (Grid 12) := box12077_8_gram5_rightRows.map Grid.ofRows
private theorem box12077_8_gram5_right_eq : splitChild? row12077Orientation.signs box12077_8_gram5_run0 0 0 8 10 (-137782141837352) true = box12077_8_gram5_right := by decide +kernel

private def box12077_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram5_left.bind (run row12077Orientation.signs 32 0xa064a063a653a3625362a062a63265326032324140312130432043b865a8639893b642a632a64286a685a6846583403184b964b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684))).map Grid.toRows)
private def box12077_8_gram6_run0 : Option (Grid 12) := box12077_8_gram6_run0Rows.map Grid.ofRows
private theorem box12077_8_gram6_run0_eq : (box12077_8_gram5_left.bind (run row12077Orientation.signs 32 0xa064a063a653a3625362a062a63265326032324140312130432043b865a8639893b642a632a64286a685a6846583403184b964b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684)) = box12077_8_gram6_run0 := by decide +kernel

private def box12077_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram6_run0.bind (run row12077Orientation.signs 6 0xa064a063a653a3625362a062))).map Grid.toRows)
private def box12077_8_gram6_run32 : Option (Grid 12) := box12077_8_gram6_run32Rows.map Grid.ofRows
private theorem box12077_8_gram6_run32_eq : (box12077_8_gram6_run0.bind (run row12077Orientation.signs 6 0xa064a063a653a3625362a062)) = box12077_8_gram6_run32 := by decide +kernel

private theorem box12077_8_gram6_run : box12077_8_gram5_left.bind (run row12077Orientation.signs 38 0xa064a063a653a3625362a062a63265326032324140312130432043b865a8639893b642a632a64286a685a6846583403184b964b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684) = box12077_8_gram6_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0xa064a063a653a3625362a062a63265326032324140312130432043b865a8639893b642a632a64286a685a6846583403184b964b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684 box12077_8_gram6_run0_eq (box12077_8_gram6_run32_eq)

def box12077_8_gram6 : Tree 12 := .close 38 0xa064a063a653a3625362a062a63265326032324140312130432043b865a8639893b642a632a64286a685a6846583403184b964b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684
private theorem box12077_8_gram6_checked : box12077_8_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram6_run (by decide +kernel)

private theorem box12077_8_gram7_run : box12077_8_gram5_right.bind (run row12077Orientation.signs 0 0x0) = box12077_8_gram5_right :=
  run_from_zero row12077Orientation.signs 0 box12077_8_gram5_right

private def box12077_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram5_right 0 0 10 11 (-184002584813056) false).map Grid.toRows)
private def box12077_8_gram7_left : Option (Grid 12) := box12077_8_gram7_leftRows.map Grid.ofRows
private theorem box12077_8_gram7_left_eq : splitChild? row12077Orientation.signs box12077_8_gram5_right 0 0 10 11 (-184002584813056) false = box12077_8_gram7_left := by decide +kernel

private def box12077_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram5_right 0 0 10 11 (-184002584813056) true).map Grid.toRows)
private def box12077_8_gram7_right : Option (Grid 12) := box12077_8_gram7_rightRows.map Grid.ofRows
private theorem box12077_8_gram7_right_eq : splitChild? row12077Orientation.signs box12077_8_gram5_right 0 0 10 11 (-184002584813056) true = box12077_8_gram7_right := by decide +kernel

private def box12077_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram7_left.bind (run row12077Orientation.signs 32 0xa641613061b9a1b7b1a7b1946084a164918361838163603240316130639843a6a19460848193b1739173403193b863b8a9b7a3b7b3a743a69385a68484b9a6b8a3b8b4a853a8a3b7b3a7))).map Grid.toRows)
private def box12077_8_gram8_run0 : Option (Grid 12) := box12077_8_gram8_run0Rows.map Grid.ofRows
private theorem box12077_8_gram8_run0_eq : (box12077_8_gram7_left.bind (run row12077Orientation.signs 32 0xa641613061b9a1b7b1a7b1946084a164918361838163603240316130639843a6a19460848193b1739173403193b863b8a9b7a3b7b3a743a69385a68484b9a6b8a3b8b4a853a8a3b7b3a7)) = box12077_8_gram8_run0 := by decide +kernel

private def box12077_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram8_run0.bind (run row12077Orientation.signs 5 0xa641613061b9a1b7b1a7))).map Grid.toRows)
private def box12077_8_gram8_run32 : Option (Grid 12) := box12077_8_gram8_run32Rows.map Grid.ofRows
private theorem box12077_8_gram8_run32_eq : (box12077_8_gram8_run0.bind (run row12077Orientation.signs 5 0xa641613061b9a1b7b1a7)) = box12077_8_gram8_run32 := by decide +kernel

private theorem box12077_8_gram8_run : box12077_8_gram7_left.bind (run row12077Orientation.signs 37 0xa641613061b9a1b7b1a7b1946084a164918361838163603240316130639843a6a19460848193b1739173403193b863b8a9b7a3b7b3a743a69385a68484b9a6b8a3b8b4a853a8a3b7b3a7) = box12077_8_gram8_run32 :=
  run_from_eq row12077Orientation.signs 32 5 0xa641613061b9a1b7b1a7b1946084a164918361838163603240316130639843a6a19460848193b1739173403193b863b8a9b7a3b7b3a743a69385a68484b9a6b8a3b8b4a853a8a3b7b3a7 box12077_8_gram8_run0_eq (box12077_8_gram8_run32_eq)

def box12077_8_gram8 : Tree 12 := .close 37 0xa641613061b9a1b7b1a7b1946084a164918361838163603240316130639843a6a19460848193b1739173403193b863b8a9b7a3b7b3a743a69385a68484b9a6b8a3b8b4a853a8a3b7b3a7
private theorem box12077_8_gram8_checked : box12077_8_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram8_run (by decide +kernel)

private def box12077_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram7_right.bind (run row12077Orientation.signs 19 0x92b682b6b286b295829595b8b5a882a6b58665a8a68565a3b173a6b853a897baa6b9a9b8b3a7))).map Grid.toRows)
private def box12077_8_gram9_run0 : Option (Grid 12) := box12077_8_gram9_run0Rows.map Grid.ofRows
private theorem box12077_8_gram9_run0_eq : (box12077_8_gram7_right.bind (run row12077Orientation.signs 19 0x92b682b6b286b295829595b8b5a882a6b58665a8a68565a3b173a6b853a897baa6b9a9b8b3a7)) = box12077_8_gram9_run0 := by decide +kernel

private theorem box12077_8_gram9_run : box12077_8_gram7_right.bind (run row12077Orientation.signs 19 0x92b682b6b286b295829595b8b5a882a6b58665a8a68565a3b173a6b853a897baa6b9a9b8b3a7) = box12077_8_gram9_run0 :=
  box12077_8_gram9_run0_eq

private def box12077_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram9_run0 0 0 8 10 (-126227031093426) false).map Grid.toRows)
private def box12077_8_gram9_left : Option (Grid 12) := box12077_8_gram9_leftRows.map Grid.ofRows
private theorem box12077_8_gram9_left_eq : splitChild? row12077Orientation.signs box12077_8_gram9_run0 0 0 8 10 (-126227031093426) false = box12077_8_gram9_left := by decide +kernel

private def box12077_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram9_run0 0 0 8 10 (-126227031093426) true).map Grid.toRows)
private def box12077_8_gram9_right : Option (Grid 12) := box12077_8_gram9_rightRows.map Grid.ofRows
private theorem box12077_8_gram9_right_eq : splitChild? row12077Orientation.signs box12077_8_gram9_run0 0 0 8 10 (-126227031093426) true = box12077_8_gram9_right := by decide +kernel

private def box12077_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram9_left.bind (run row12077Orientation.signs 26 0x321021a932a8a1b792b682b6b2958295b194a19491a2b13232412130a9b895b8b5a8b4a832a8a3b7b3a743a642a6a685a385a285))).map Grid.toRows)
private def box12077_8_gram10_run0 : Option (Grid 12) := box12077_8_gram10_run0Rows.map Grid.ofRows
private theorem box12077_8_gram10_run0_eq : (box12077_8_gram9_left.bind (run row12077Orientation.signs 26 0x321021a932a8a1b792b682b6b2958295b194a19491a2b13232412130a9b895b8b5a8b4a832a8a3b7b3a743a642a6a685a385a285)) = box12077_8_gram10_run0 := by decide +kernel

private theorem box12077_8_gram10_run : box12077_8_gram9_left.bind (run row12077Orientation.signs 26 0x321021a932a8a1b792b682b6b2958295b194a19491a2b13232412130a9b895b8b5a8b4a832a8a3b7b3a743a642a6a685a385a285) = box12077_8_gram10_run0 :=
  box12077_8_gram10_run0_eq

def box12077_8_gram10 : Tree 12 := .close 26 0x321021a932a8a1b792b682b6b2958295b194a19491a2b13232412130a9b895b8b5a8b4a832a8a3b7b3a743a642a6a685a385a285
private theorem box12077_8_gram10_checked : box12077_8_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram10_run (by decide +kernel)

private def box12077_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram9_right.bind (run row12077Orientation.signs 14 0x312032a8219792b682b6b286b2958295729597ba72a9a9b895b8b5a8))).map Grid.toRows)
private def box12077_8_gram11_run0 : Option (Grid 12) := box12077_8_gram11_run0Rows.map Grid.ofRows
private theorem box12077_8_gram11_run0_eq : (box12077_8_gram9_right.bind (run row12077Orientation.signs 14 0x312032a8219792b682b6b286b2958295729597ba72a9a9b895b8b5a8)) = box12077_8_gram11_run0 := by decide +kernel

private theorem box12077_8_gram11_run : box12077_8_gram9_right.bind (run row12077Orientation.signs 14 0x312032a8219792b682b6b286b2958295729597ba72a9a9b895b8b5a8) = box12077_8_gram11_run0 :=
  box12077_8_gram11_run0_eq

def box12077_8_gram11 : Tree 12 := .close 14 0x312032a8219792b682b6b286b2958295729597ba72a9a9b895b8b5a8
private theorem box12077_8_gram11_checked : box12077_8_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram11_run (by decide +kernel)

def box12077_8_gram9 : Tree 12 := .split 19 0x92b682b6b286b295829595b8b5a882a6b58665a8a68565a3b173a6b853a897baa6b9a9b8b3a7 8 10 (-126227031093426) box12077_8_gram10 box12077_8_gram11
private theorem box12077_8_gram9_checked : box12077_8_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram9_run box12077_8_gram9_left_eq box12077_8_gram9_right_eq box12077_8_gram10_checked box12077_8_gram11_checked

def box12077_8_gram7 : Tree 12 := .split 0 0x0 10 11 (-184002584813056) box12077_8_gram8 box12077_8_gram9
private theorem box12077_8_gram7_checked : box12077_8_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram7_run box12077_8_gram7_left_eq box12077_8_gram7_right_eq box12077_8_gram8_checked box12077_8_gram9_checked

def box12077_8_gram5 : Tree 12 := .split 3 0xa6b8a3b7b3a7 8 10 (-137782141837352) box12077_8_gram6 box12077_8_gram7
private theorem box12077_8_gram5_checked : box12077_8_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram5_run box12077_8_gram5_left_eq box12077_8_gram5_right_eq box12077_8_gram6_checked box12077_8_gram7_checked

private theorem box12077_8_gram12_run : box12077_8_gram4_right.bind (run row12077Orientation.signs 0 0x0) = box12077_8_gram4_right :=
  run_from_zero row12077Orientation.signs 0 box12077_8_gram4_right

private def box12077_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram4_right 0 0 8 10 (-137782141837352) false).map Grid.toRows)
private def box12077_8_gram12_left : Option (Grid 12) := box12077_8_gram12_leftRows.map Grid.ofRows
private theorem box12077_8_gram12_left_eq : splitChild? row12077Orientation.signs box12077_8_gram4_right 0 0 8 10 (-137782141837352) false = box12077_8_gram12_left := by decide +kernel

private def box12077_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram4_right 0 0 8 10 (-137782141837352) true).map Grid.toRows)
private def box12077_8_gram12_right : Option (Grid 12) := box12077_8_gram12_rightRows.map Grid.ofRows
private theorem box12077_8_gram12_right_eq : splitChild? row12077Orientation.signs box12077_8_gram4_right 0 0 8 10 (-137782141837352) true = box12077_8_gram12_right := by decide +kernel

private def box12077_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram12_left.bind (run row12077Orientation.signs 13 0xb28675a893b682b687b3a6b9b2a9a9b863b8b3a782a5a385a285))).map Grid.toRows)
private def box12077_8_gram13_run0 : Option (Grid 12) := box12077_8_gram13_run0Rows.map Grid.ofRows
private theorem box12077_8_gram13_run0_eq : (box12077_8_gram12_left.bind (run row12077Orientation.signs 13 0xb28675a893b682b687b3a6b9b2a9a9b863b8b3a782a5a385a285)) = box12077_8_gram13_run0 := by decide +kernel

private theorem box12077_8_gram13_run : box12077_8_gram12_left.bind (run row12077Orientation.signs 13 0xb28675a893b682b687b3a6b9b2a9a9b863b8b3a782a5a385a285) = box12077_8_gram13_run0 :=
  box12077_8_gram13_run0_eq

private def box12077_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram13_run0 0 0 10 11 (-137782141837352) false).map Grid.toRows)
private def box12077_8_gram13_left : Option (Grid 12) := box12077_8_gram13_leftRows.map Grid.ofRows
private theorem box12077_8_gram13_left_eq : splitChild? row12077Orientation.signs box12077_8_gram13_run0 0 0 10 11 (-137782141837352) false = box12077_8_gram13_left := by decide +kernel

private def box12077_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram13_run0 0 0 10 11 (-137782141837352) true).map Grid.toRows)
private def box12077_8_gram13_right : Option (Grid 12) := box12077_8_gram13_rightRows.map Grid.ofRows
private theorem box12077_8_gram13_right_eq : splitChild? row12077Orientation.signs box12077_8_gram13_run0 0 0 10 11 (-137782141837352) true = box12077_8_gram13_right := by decide +kernel

private def box12077_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram13_left.bind (run row12077Orientation.signs 18 0x312021b882a632a6a685b19465a38193b17391a2b4a9a9b8a6b8a3b893b853a8b3a7a163))).map Grid.toRows)
private def box12077_8_gram14_run0 : Option (Grid 12) := box12077_8_gram14_run0Rows.map Grid.ofRows
private theorem box12077_8_gram14_run0_eq : (box12077_8_gram13_left.bind (run row12077Orientation.signs 18 0x312021b882a632a6a685b19465a38193b17391a2b4a9a9b8a6b8a3b893b853a8b3a7a163)) = box12077_8_gram14_run0 := by decide +kernel

private theorem box12077_8_gram14_run : box12077_8_gram13_left.bind (run row12077Orientation.signs 18 0x312021b882a632a6a685b19465a38193b17391a2b4a9a9b8a6b8a3b893b853a8b3a7a163) = box12077_8_gram14_run0 :=
  box12077_8_gram14_run0_eq

def box12077_8_gram14 : Tree 12 := .close 18 0x312021b882a632a6a685b19465a38193b17391a2b4a9a9b8a6b8a3b893b853a8b3a7a163
private theorem box12077_8_gram14_checked : box12077_8_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram14_run (by decide +kernel)

private def box12077_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram13_right.bind (run row12077Orientation.signs 3 0xa5b8b5a8b5a7))).map Grid.toRows)
private def box12077_8_gram15_run0 : Option (Grid 12) := box12077_8_gram15_run0Rows.map Grid.ofRows
private theorem box12077_8_gram15_run0_eq : (box12077_8_gram13_right.bind (run row12077Orientation.signs 3 0xa5b8b5a8b5a7)) = box12077_8_gram15_run0 := by decide +kernel

private theorem box12077_8_gram15_run : box12077_8_gram13_right.bind (run row12077Orientation.signs 3 0xa5b8b5a8b5a7) = box12077_8_gram15_run0 :=
  box12077_8_gram15_run0_eq

def box12077_8_gram15 : Tree 12 := .close 3 0xa5b8b5a8b5a7
private theorem box12077_8_gram15_checked : box12077_8_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram15_run (by decide +kernel)

def box12077_8_gram13 : Tree 12 := .split 13 0xb28675a893b682b687b3a6b9b2a9a9b863b8b3a782a5a385a285 10 11 (-137782141837352) box12077_8_gram14 box12077_8_gram15
private theorem box12077_8_gram13_checked : box12077_8_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram13_run box12077_8_gram13_left_eq box12077_8_gram13_right_eq box12077_8_gram14_checked box12077_8_gram15_checked

private def box12077_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram12_right.bind (run row12077Orientation.signs 11 0xb8a5b5a8ba86b586a685658282a6a6b8a6b9a9b8a685))).map Grid.toRows)
private def box12077_8_gram16_run0 : Option (Grid 12) := box12077_8_gram16_run0Rows.map Grid.ofRows
private theorem box12077_8_gram16_run0_eq : (box12077_8_gram12_right.bind (run row12077Orientation.signs 11 0xb8a5b5a8ba86b586a685658282a6a6b8a6b9a9b8a685)) = box12077_8_gram16_run0 := by decide +kernel

private theorem box12077_8_gram16_run : box12077_8_gram12_right.bind (run row12077Orientation.signs 11 0xb8a5b5a8ba86b586a685658282a6a6b8a6b9a9b8a685) = box12077_8_gram16_run0 :=
  box12077_8_gram16_run0_eq

def box12077_8_gram16 : Tree 12 := .close 11 0xb8a5b5a8ba86b586a685658282a6a6b8a6b9a9b8a685
private theorem box12077_8_gram16_checked : box12077_8_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram16_run (by decide +kernel)

def box12077_8_gram12 : Tree 12 := .split 0 0x0 8 10 (-137782141837352) box12077_8_gram13 box12077_8_gram16
private theorem box12077_8_gram12_checked : box12077_8_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram12_run box12077_8_gram12_left_eq box12077_8_gram12_right_eq box12077_8_gram13_checked box12077_8_gram16_checked

def box12077_8_gram4 : Tree 12 := .split 3 0x84a6a685a385 10 11 (-160892363325204) box12077_8_gram5 box12077_8_gram12
private theorem box12077_8_gram4_checked : box12077_8_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram4_run box12077_8_gram4_left_eq box12077_8_gram4_right_eq box12077_8_gram5_checked box12077_8_gram12_checked

def box12077_8_gram2 : Tree 12 := .split 1 0xa3b7 8 10 (-160892363325204) box12077_8_gram3 box12077_8_gram4
private theorem box12077_8_gram2_checked : box12077_8_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram2_run box12077_8_gram2_left_eq box12077_8_gram2_right_eq box12077_8_gram3_checked box12077_8_gram4_checked

private def box12077_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram1_right.bind (run row12077Orientation.signs 32 0xa986a9b5a8b5ba85b592a6b9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286ba85b5926582b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8))).map Grid.toRows)
private def box12077_8_gram17_run0 : Option (Grid 12) := box12077_8_gram17_run0Rows.map Grid.ofRows
private theorem box12077_8_gram17_run0_eq : (box12077_8_gram1_right.bind (run row12077Orientation.signs 32 0xa986a9b5a8b5ba85b592a6b9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286ba85b5926582b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8)) = box12077_8_gram17_run0 := by decide +kernel

private def box12077_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram17_run0.bind (run row12077Orientation.signs 5 0xa986a9b5a8b5ba85b592))).map Grid.toRows)
private def box12077_8_gram17_run32 : Option (Grid 12) := box12077_8_gram17_run32Rows.map Grid.ofRows
private theorem box12077_8_gram17_run32_eq : (box12077_8_gram17_run0.bind (run row12077Orientation.signs 5 0xa986a9b5a8b5ba85b592)) = box12077_8_gram17_run32 := by decide +kernel

private theorem box12077_8_gram17_run : box12077_8_gram1_right.bind (run row12077Orientation.signs 37 0xa986a9b5a8b5ba85b592a6b9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286ba85b5926582b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8) = box12077_8_gram17_run32 :=
  run_from_eq row12077Orientation.signs 32 5 0xa986a9b5a8b5ba85b592a6b9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286ba85b5926582b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8 box12077_8_gram17_run0_eq (box12077_8_gram17_run32_eq)

def box12077_8_gram17 : Tree 12 := .close 37 0xa986a9b5a8b5ba85b592a6b9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286ba85b5926582b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8
private theorem box12077_8_gram17_checked : box12077_8_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram17_run (by decide +kernel)

def box12077_8_gram1 : Tree 12 := .split 1 0xa285 10 11 (-114671920349500) box12077_8_gram2 box12077_8_gram17
theorem box12077_8_gram1_checked : box12077_8_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram1_run box12077_8_gram1_left_eq box12077_8_gram1_right_eq box12077_8_gram2_checked box12077_8_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
