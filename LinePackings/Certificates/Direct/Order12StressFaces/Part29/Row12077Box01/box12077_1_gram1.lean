module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box01.Bounds

/-! # Gram checks for row 12077 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram0_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_1_gram1_run0 : Option (Grid 12) := box12077_1_gram1_run0Rows.map Grid.ofRows
private theorem box12077_1_gram1_run0_eq : (box12077_1_gram0_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_1_gram1_run0 := by decide +kernel

private theorem box12077_1_gram1_run : box12077_1_gram0_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_1_gram1_run0 :=
  box12077_1_gram1_run0_eq

private def box12077_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram1_run0 0 0 10 11 (-109603744591010) false).map Grid.toRows)
private def box12077_1_gram1_left : Option (Grid 12) := box12077_1_gram1_leftRows.map Grid.ofRows
private theorem box12077_1_gram1_left_eq : splitChild? row12077Orientation.signs box12077_1_gram1_run0 0 0 10 11 (-109603744591010) false = box12077_1_gram1_left := by decide +kernel

private def box12077_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram1_run0 0 0 10 11 (-109603744591010) true).map Grid.toRows)
private def box12077_1_gram1_right : Option (Grid 12) := box12077_1_gram1_rightRows.map Grid.ofRows
private theorem box12077_1_gram1_right_eq : splitChild? row12077Orientation.signs box12077_1_gram1_run0 0 0 10 11 (-109603744591010) true = box12077_1_gram1_right := by decide +kernel

private def box12077_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12077_1_gram2_run0 : Option (Grid 12) := box12077_1_gram2_run0Rows.map Grid.ofRows
private theorem box12077_1_gram2_run0_eq : (box12077_1_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_1_gram2_run0 := by decide +kernel

private theorem box12077_1_gram2_run : box12077_1_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_1_gram2_run0 :=
  box12077_1_gram2_run0_eq

private def box12077_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram2_run0 0 0 8 10 (-157065249771695) false).map Grid.toRows)
private def box12077_1_gram2_left : Option (Grid 12) := box12077_1_gram2_leftRows.map Grid.ofRows
private theorem box12077_1_gram2_left_eq : splitChild? row12077Orientation.signs box12077_1_gram2_run0 0 0 8 10 (-157065249771695) false = box12077_1_gram2_left := by decide +kernel

private def box12077_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram2_run0 0 0 8 10 (-157065249771695) true).map Grid.toRows)
private def box12077_1_gram2_right : Option (Grid 12) := box12077_1_gram2_rightRows.map Grid.ofRows
private theorem box12077_1_gram2_right_eq : splitChild? row12077Orientation.signs box12077_1_gram2_run0 0 0 8 10 (-157065249771695) true = box12077_1_gram2_right := by decide +kernel

private def box12077_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram2_left.bind (run row12077Orientation.signs 32 0x10a3a192a3629132324121304320321042a921a96398439832984286a16391a24031613093b843b86398b3a793b6a685a385a285a6846084a16384a265826130a6b863b853a8b3a7428684a582a5a295a985a385a684))).map Grid.toRows)
private def box12077_1_gram3_run0 : Option (Grid 12) := box12077_1_gram3_run0Rows.map Grid.ofRows
private theorem box12077_1_gram3_run0_eq : (box12077_1_gram2_left.bind (run row12077Orientation.signs 32 0x10a3a192a3629132324121304320321042a921a96398439832984286a16391a24031613093b843b86398b3a793b6a685a385a285a6846084a16384a265826130a6b863b853a8b3a7428684a582a5a295a985a385a684)) = box12077_1_gram3_run0 := by decide +kernel

private def box12077_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram3_run0.bind (run row12077Orientation.signs 11 0x10a3a192a3629132324121304320321042a921a96398))).map Grid.toRows)
private def box12077_1_gram3_run32 : Option (Grid 12) := box12077_1_gram3_run32Rows.map Grid.ofRows
private theorem box12077_1_gram3_run32_eq : (box12077_1_gram3_run0.bind (run row12077Orientation.signs 11 0x10a3a192a3629132324121304320321042a921a96398)) = box12077_1_gram3_run32 := by decide +kernel

private theorem box12077_1_gram3_run : box12077_1_gram2_left.bind (run row12077Orientation.signs 43 0x10a3a192a3629132324121304320321042a921a96398439832984286a16391a24031613093b843b86398b3a793b6a685a385a285a6846084a16384a265826130a6b863b853a8b3a7428684a582a5a295a985a385a684) = box12077_1_gram3_run32 :=
  run_from_eq row12077Orientation.signs 32 11 0x10a3a192a3629132324121304320321042a921a96398439832984286a16391a24031613093b843b86398b3a793b6a685a385a285a6846084a16384a265826130a6b863b853a8b3a7428684a582a5a295a985a385a684 box12077_1_gram3_run0_eq (box12077_1_gram3_run32_eq)

def box12077_1_gram3 : Tree 12 := .close 43 0x10a3a192a3629132324121304320321042a921a96398439832984286a16391a24031613093b843b86398b3a793b6a685a385a285a6846084a16384a265826130a6b863b853a8b3a7428684a582a5a295a985a385a684
private theorem box12077_1_gram3_checked : box12077_1_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box12077_1_gram3_run (by decide +kernel)

private def box12077_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram2_right.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_1_gram4_run0 : Option (Grid 12) := box12077_1_gram4_run0Rows.map Grid.ofRows
private theorem box12077_1_gram4_run0_eq : (box12077_1_gram2_right.bind (run row12077Orientation.signs 1 0xa285)) = box12077_1_gram4_run0 := by decide +kernel

private theorem box12077_1_gram4_run : box12077_1_gram2_right.bind (run row12077Orientation.signs 1 0xa285) = box12077_1_gram4_run0 :=
  box12077_1_gram4_run0_eq

private def box12077_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram4_run0 0 0 10 11 (-157065249771695) false).map Grid.toRows)
private def box12077_1_gram4_left : Option (Grid 12) := box12077_1_gram4_leftRows.map Grid.ofRows
private theorem box12077_1_gram4_left_eq : splitChild? row12077Orientation.signs box12077_1_gram4_run0 0 0 10 11 (-157065249771695) false = box12077_1_gram4_left := by decide +kernel

private def box12077_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram4_run0 0 0 10 11 (-157065249771695) true).map Grid.toRows)
private def box12077_1_gram4_right : Option (Grid 12) := box12077_1_gram4_rightRows.map Grid.ofRows
private theorem box12077_1_gram4_right_eq : splitChild? row12077Orientation.signs box12077_1_gram4_run0 0 0 10 11 (-157065249771695) true = box12077_1_gram4_right := by decide +kernel

private def box12077_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram4_left.bind (run row12077Orientation.signs 5 0xa3b7b3a7a6b8a3b7b3a7))).map Grid.toRows)
private def box12077_1_gram5_run0 : Option (Grid 12) := box12077_1_gram5_run0Rows.map Grid.ofRows
private theorem box12077_1_gram5_run0_eq : (box12077_1_gram4_left.bind (run row12077Orientation.signs 5 0xa3b7b3a7a6b8a3b7b3a7)) = box12077_1_gram5_run0 := by decide +kernel

private theorem box12077_1_gram5_run : box12077_1_gram4_left.bind (run row12077Orientation.signs 5 0xa3b7b3a7a6b8a3b7b3a7) = box12077_1_gram5_run0 :=
  box12077_1_gram5_run0_eq

private def box12077_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram5_run0 0 0 8 10 (-133334497181353) false).map Grid.toRows)
private def box12077_1_gram5_left : Option (Grid 12) := box12077_1_gram5_leftRows.map Grid.ofRows
private theorem box12077_1_gram5_left_eq : splitChild? row12077Orientation.signs box12077_1_gram5_run0 0 0 8 10 (-133334497181353) false = box12077_1_gram5_left := by decide +kernel

private def box12077_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram5_run0 0 0 8 10 (-133334497181353) true).map Grid.toRows)
private def box12077_1_gram5_right : Option (Grid 12) := box12077_1_gram5_rightRows.map Grid.ofRows
private theorem box12077_1_gram5_right_eq : splitChild? row12077Orientation.signs box12077_1_gram5_run0 0 0 8 10 (-133334497181353) true = box12077_1_gram5_right := by decide +kernel

private def box12077_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram5_left.bind (run row12077Orientation.signs 29 0x406360323241403121306320432043b8b3a732a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684))).map Grid.toRows)
private def box12077_1_gram6_run0 : Option (Grid 12) := box12077_1_gram6_run0Rows.map Grid.ofRows
private theorem box12077_1_gram6_run0_eq : (box12077_1_gram5_left.bind (run row12077Orientation.signs 29 0x406360323241403121306320432043b8b3a732a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684)) = box12077_1_gram6_run0 := by decide +kernel

private theorem box12077_1_gram6_run : box12077_1_gram5_left.bind (run row12077Orientation.signs 29 0x406360323241403121306320432043b8b3a732a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684) = box12077_1_gram6_run0 :=
  box12077_1_gram6_run0_eq

def box12077_1_gram6 : Tree 12 := .close 29 0x406360323241403121306320432043b8b3a732a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684
private theorem box12077_1_gram6_checked : box12077_1_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_1_gram6_run (by decide +kernel)

private def box12077_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram5_right.bind (run row12077Orientation.signs 1 0x84a6))).map Grid.toRows)
private def box12077_1_gram7_run0 : Option (Grid 12) := box12077_1_gram7_run0Rows.map Grid.ofRows
private theorem box12077_1_gram7_run0_eq : (box12077_1_gram5_right.bind (run row12077Orientation.signs 1 0x84a6)) = box12077_1_gram7_run0 := by decide +kernel

private theorem box12077_1_gram7_run : box12077_1_gram5_right.bind (run row12077Orientation.signs 1 0x84a6) = box12077_1_gram7_run0 :=
  box12077_1_gram7_run0_eq

private def box12077_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram7_run0 0 0 10 11 (-180796002362037) false).map Grid.toRows)
private def box12077_1_gram7_left : Option (Grid 12) := box12077_1_gram7_leftRows.map Grid.ofRows
private theorem box12077_1_gram7_left_eq : splitChild? row12077Orientation.signs box12077_1_gram7_run0 0 0 10 11 (-180796002362037) false = box12077_1_gram7_left := by decide +kernel

private def box12077_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram7_run0 0 0 10 11 (-180796002362037) true).map Grid.toRows)
private def box12077_1_gram7_right : Option (Grid 12) := box12077_1_gram7_rightRows.map Grid.ofRows
private theorem box12077_1_gram7_right_eq : splitChild? row12077Orientation.signs box12077_1_gram7_run0 0 0 10 11 (-180796002362037) true = box12077_1_gram7_right := by decide +kernel

private def box12077_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram7_left.bind (run row12077Orientation.signs 32 0xa196a68591a461a4a632653291326132a92121306120321021a9a1b7b1a4a19491a22130321021a9a1b7b194a19491a29385a1946583b17391a253a8b3a7a19491a2917272a9a3b7b3a7213097baa9b8a9b7a3b7b3a7326097baa9b797baa9b797baa9b7a684608497ba84b9a9b8a3b8b4a8a9b7))).map Grid.toRows)
private def box12077_1_gram8_run0 : Option (Grid 12) := box12077_1_gram8_run0Rows.map Grid.ofRows
private theorem box12077_1_gram8_run0_eq : (box12077_1_gram7_left.bind (run row12077Orientation.signs 32 0xa196a68591a461a4a632653291326132a92121306120321021a9a1b7b1a4a19491a22130321021a9a1b7b194a19491a29385a1946583b17391a253a8b3a7a19491a2917272a9a3b7b3a7213097baa9b8a9b7a3b7b3a7326097baa9b797baa9b797baa9b7a684608497ba84b9a9b8a3b8b4a8a9b7)) = box12077_1_gram8_run0 := by decide +kernel

private def box12077_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram8_run0.bind (run row12077Orientation.signs 26 0xa196a68591a461a4a632653291326132a92121306120321021a9a1b7b1a4a19491a22130321021a9a1b7b194a19491a29385a194))).map Grid.toRows)
private def box12077_1_gram8_run32 : Option (Grid 12) := box12077_1_gram8_run32Rows.map Grid.ofRows
private theorem box12077_1_gram8_run32_eq : (box12077_1_gram8_run0.bind (run row12077Orientation.signs 26 0xa196a68591a461a4a632653291326132a92121306120321021a9a1b7b1a4a19491a22130321021a9a1b7b194a19491a29385a194)) = box12077_1_gram8_run32 := by decide +kernel

private theorem box12077_1_gram8_run : box12077_1_gram7_left.bind (run row12077Orientation.signs 58 0xa196a68591a461a4a632653291326132a92121306120321021a9a1b7b1a4a19491a22130321021a9a1b7b194a19491a29385a1946583b17391a253a8b3a7a19491a2917272a9a3b7b3a7213097baa9b8a9b7a3b7b3a7326097baa9b797baa9b797baa9b7a684608497ba84b9a9b8a3b8b4a8a9b7) = box12077_1_gram8_run32 :=
  run_from_eq row12077Orientation.signs 32 26 0xa196a68591a461a4a632653291326132a92121306120321021a9a1b7b1a4a19491a22130321021a9a1b7b194a19491a29385a1946583b17391a253a8b3a7a19491a2917272a9a3b7b3a7213097baa9b8a9b7a3b7b3a7326097baa9b797baa9b797baa9b7a684608497ba84b9a9b8a3b8b4a8a9b7 box12077_1_gram8_run0_eq (box12077_1_gram8_run32_eq)

def box12077_1_gram8 : Tree 12 := .close 58 0xa196a68591a461a4a632653291326132a92121306120321021a9a1b7b1a4a19491a22130321021a9a1b7b194a19491a29385a1946583b17391a253a8b3a7a19491a2917272a9a3b7b3a7213097baa9b8a9b7a3b7b3a7326097baa9b797baa9b797baa9b7a684608497ba84b9a9b8a3b8b4a8a9b7
private theorem box12077_1_gram8_checked : box12077_1_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_1_gram8_run (by decide +kernel)

private def box12077_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram7_right.bind (run row12077Orientation.signs 16 0x3041402121303210219743a642a632a6a68565a372a9a6b897baa6b9a9b853a8))).map Grid.toRows)
private def box12077_1_gram9_run0 : Option (Grid 12) := box12077_1_gram9_run0Rows.map Grid.ofRows
private theorem box12077_1_gram9_run0_eq : (box12077_1_gram7_right.bind (run row12077Orientation.signs 16 0x3041402121303210219743a642a632a6a68565a372a9a6b897baa6b9a9b853a8)) = box12077_1_gram9_run0 := by decide +kernel

private theorem box12077_1_gram9_run : box12077_1_gram7_right.bind (run row12077Orientation.signs 16 0x3041402121303210219743a642a632a6a68565a372a9a6b897baa6b9a9b853a8) = box12077_1_gram9_run0 :=
  box12077_1_gram9_run0_eq

def box12077_1_gram9 : Tree 12 := .close 16 0x3041402121303210219743a642a632a6a68565a372a9a6b897baa6b9a9b853a8
private theorem box12077_1_gram9_checked : box12077_1_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram9_run (by decide +kernel)

def box12077_1_gram7 : Tree 12 := .split 1 0x84a6 10 11 (-180796002362037) box12077_1_gram8 box12077_1_gram9
private theorem box12077_1_gram7_checked : box12077_1_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_1_gram7_run box12077_1_gram7_left_eq box12077_1_gram7_right_eq box12077_1_gram8_checked box12077_1_gram9_checked

def box12077_1_gram5 : Tree 12 := .split 5 0xa3b7b3a7a6b8a3b7b3a7 8 10 (-133334497181353) box12077_1_gram6 box12077_1_gram7
private theorem box12077_1_gram5_checked : box12077_1_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram5_run box12077_1_gram5_left_eq box12077_1_gram5_right_eq box12077_1_gram6_checked box12077_1_gram7_checked

private def box12077_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_1_gram10_run0 : Option (Grid 12) := box12077_1_gram10_run0Rows.map Grid.ofRows
private theorem box12077_1_gram10_run0_eq : (box12077_1_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_1_gram10_run0 := by decide +kernel

private theorem box12077_1_gram10_run : box12077_1_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_1_gram10_run0 :=
  box12077_1_gram10_run0_eq

private def box12077_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram10_run0 0 0 8 10 (-133334497181353) false).map Grid.toRows)
private def box12077_1_gram10_left : Option (Grid 12) := box12077_1_gram10_leftRows.map Grid.ofRows
private theorem box12077_1_gram10_left_eq : splitChild? row12077Orientation.signs box12077_1_gram10_run0 0 0 8 10 (-133334497181353) false = box12077_1_gram10_left := by decide +kernel

private def box12077_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram10_run0 0 0 8 10 (-133334497181353) true).map Grid.toRows)
private def box12077_1_gram10_right : Option (Grid 12) := box12077_1_gram10_rightRows.map Grid.ofRows
private theorem box12077_1_gram10_right_eq : splitChild? row12077Orientation.signs box12077_1_gram10_run0 0 0 8 10 (-133334497181353) true = box12077_1_gram10_right := by decide +kernel

private def box12077_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram10_left.bind (run row12077Orientation.signs 32 0xa163a192a362913261323241613021306398329892b682b643a642a6b286a685608491a2658293b8b2a893b682b6a6b9a9b8b2a8b3a784a682a5a685a385a285))).map Grid.toRows)
private def box12077_1_gram11_run0 : Option (Grid 12) := box12077_1_gram11_run0Rows.map Grid.ofRows
private theorem box12077_1_gram11_run0_eq : (box12077_1_gram10_left.bind (run row12077Orientation.signs 32 0xa163a192a362913261323241613021306398329892b682b643a642a6b286a685608491a2658293b8b2a893b682b6a6b9a9b8b2a8b3a784a682a5a685a385a285)) = box12077_1_gram11_run0 := by decide +kernel

private theorem box12077_1_gram11_run : box12077_1_gram10_left.bind (run row12077Orientation.signs 32 0xa163a192a362913261323241613021306398329892b682b643a642a6b286a685608491a2658293b8b2a893b682b6a6b9a9b8b2a8b3a784a682a5a685a385a285) = box12077_1_gram11_run0 :=
  box12077_1_gram11_run0_eq

def box12077_1_gram11 : Tree 12 := .close 32 0xa163a192a362913261323241613021306398329892b682b643a642a6b286a685608491a2658293b8b2a893b682b6a6b9a9b8b2a8b3a784a682a5a685a385a285
private theorem box12077_1_gram11_checked : box12077_1_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box12077_1_gram11_run (by decide +kernel)

private def box12077_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram10_right.bind (run row12077Orientation.signs 6 0xb8a6ba86a685658282a6a6b8))).map Grid.toRows)
private def box12077_1_gram12_run0 : Option (Grid 12) := box12077_1_gram12_run0Rows.map Grid.ofRows
private theorem box12077_1_gram12_run0_eq : (box12077_1_gram10_right.bind (run row12077Orientation.signs 6 0xb8a6ba86a685658282a6a6b8)) = box12077_1_gram12_run0 := by decide +kernel

private theorem box12077_1_gram12_run : box12077_1_gram10_right.bind (run row12077Orientation.signs 6 0xb8a6ba86a685658282a6a6b8) = box12077_1_gram12_run0 :=
  box12077_1_gram12_run0_eq

def box12077_1_gram12 : Tree 12 := .close 6 0xb8a6ba86a685658282a6a6b8
private theorem box12077_1_gram12_checked : box12077_1_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram12_run (by decide +kernel)

def box12077_1_gram10 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-133334497181353) box12077_1_gram11 box12077_1_gram12
private theorem box12077_1_gram10_checked : box12077_1_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box12077_1_gram10_run box12077_1_gram10_left_eq box12077_1_gram10_right_eq box12077_1_gram11_checked box12077_1_gram12_checked

def box12077_1_gram4 : Tree 12 := .split 1 0xa285 10 11 (-157065249771695) box12077_1_gram5 box12077_1_gram10
private theorem box12077_1_gram4_checked : box12077_1_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_1_gram4_run box12077_1_gram4_left_eq box12077_1_gram4_right_eq box12077_1_gram5_checked box12077_1_gram10_checked

def box12077_1_gram2 : Tree 12 := .split 1 0xa3b7 8 10 (-157065249771695) box12077_1_gram3 box12077_1_gram4
private theorem box12077_1_gram2_checked : box12077_1_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram2_run box12077_1_gram2_left_eq box12077_1_gram2_right_eq box12077_1_gram3_checked box12077_1_gram4_checked

private def box12077_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram1_right.bind (run row12077Orientation.signs 23 0xa652a6b9a2b9a9b8a9b692b6b286a8b5ba85a685b5926582a8b9a6b9b2a9a9b882b6a295ba85b59282b9b2a9a9b8))).map Grid.toRows)
private def box12077_1_gram13_run0 : Option (Grid 12) := box12077_1_gram13_run0Rows.map Grid.ofRows
private theorem box12077_1_gram13_run0_eq : (box12077_1_gram1_right.bind (run row12077Orientation.signs 23 0xa652a6b9a2b9a9b8a9b692b6b286a8b5ba85a685b5926582a8b9a6b9b2a9a9b882b6a295ba85b59282b9b2a9a9b8)) = box12077_1_gram13_run0 := by decide +kernel

private theorem box12077_1_gram13_run : box12077_1_gram1_right.bind (run row12077Orientation.signs 23 0xa652a6b9a2b9a9b8a9b692b6b286a8b5ba85a685b5926582a8b9a6b9b2a9a9b882b6a295ba85b59282b9b2a9a9b8) = box12077_1_gram13_run0 :=
  box12077_1_gram13_run0_eq

def box12077_1_gram13 : Tree 12 := .close 23 0xa652a6b9a2b9a9b8a9b692b6b286a8b5ba85a685b5926582a8b9a6b9b2a9a9b882b6a295ba85b59282b9b2a9a9b8
private theorem box12077_1_gram13_checked : box12077_1_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram13_run (by decide +kernel)

def box12077_1_gram1 : Tree 12 := .split 1 0xa285 10 11 (-109603744591010) box12077_1_gram2 box12077_1_gram13
theorem box12077_1_gram1_checked : box12077_1_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram1_run box12077_1_gram1_left_eq box12077_1_gram1_right_eq box12077_1_gram2_checked box12077_1_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
