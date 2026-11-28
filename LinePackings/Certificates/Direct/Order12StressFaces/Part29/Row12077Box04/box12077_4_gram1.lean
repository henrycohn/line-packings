module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box04.Bounds

/-! # Gram checks for row 12077 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram0_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_4_gram1_run0 : Option (Grid 12) := box12077_4_gram1_run0Rows.map Grid.ofRows
private theorem box12077_4_gram1_run0_eq : (box12077_4_gram0_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_4_gram1_run0 := by decide +kernel

private theorem box12077_4_gram1_run : box12077_4_gram0_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_4_gram1_run0 :=
  box12077_4_gram1_run0_eq

private def box12077_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram1_run0 0 0 10 11 (-111770001300544) false).map Grid.toRows)
private def box12077_4_gram1_left : Option (Grid 12) := box12077_4_gram1_leftRows.map Grid.ofRows
private theorem box12077_4_gram1_left_eq : splitChild? row12077Orientation.signs box12077_4_gram1_run0 0 0 10 11 (-111770001300544) false = box12077_4_gram1_left := by decide +kernel

private def box12077_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram1_run0 0 0 10 11 (-111770001300544) true).map Grid.toRows)
private def box12077_4_gram1_right : Option (Grid 12) := box12077_4_gram1_rightRows.map Grid.ofRows
private theorem box12077_4_gram1_right_eq : splitChild? row12077Orientation.signs box12077_4_gram1_run0 0 0 10 11 (-111770001300544) true = box12077_4_gram1_right := by decide +kernel

private def box12077_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12077_4_gram2_run0 : Option (Grid 12) := box12077_4_gram2_run0Rows.map Grid.ofRows
private theorem box12077_4_gram2_run0_eq : (box12077_4_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_4_gram2_run0 := by decide +kernel

private theorem box12077_4_gram2_run : box12077_4_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_4_gram2_run0 :=
  box12077_4_gram2_run0_eq

private def box12077_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram2_run0 0 0 8 10 (-158702531986861) false).map Grid.toRows)
private def box12077_4_gram2_left : Option (Grid 12) := box12077_4_gram2_leftRows.map Grid.ofRows
private theorem box12077_4_gram2_left_eq : splitChild? row12077Orientation.signs box12077_4_gram2_run0 0 0 8 10 (-158702531986861) false = box12077_4_gram2_left := by decide +kernel

private def box12077_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram2_run0 0 0 8 10 (-158702531986861) true).map Grid.toRows)
private def box12077_4_gram2_right : Option (Grid 12) := box12077_4_gram2_rightRows.map Grid.ofRows
private theorem box12077_4_gram2_right_eq : splitChild? row12077Orientation.signs box12077_4_gram2_run0 0 0 8 10 (-158702531986861) true = box12077_4_gram2_right := by decide +kernel

private def box12077_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram2_left.bind (run row12077Orientation.signs 32 0xa63232412130321042a921a943b8a1b732a6a685b194b4634263a16391a2436161302130321021a96398619860848193a163816391a26582603240313260613093b843b86398b3a793b643a682a5a685a385a285a6846084a16365826130a6b984b984a963b8b4a853a8b3a782a5a295a985a385a684))).map Grid.toRows)
private def box12077_4_gram3_run0 : Option (Grid 12) := box12077_4_gram3_run0Rows.map Grid.ofRows
private theorem box12077_4_gram3_run0_eq : (box12077_4_gram2_left.bind (run row12077Orientation.signs 32 0xa63232412130321042a921a943b8a1b732a6a685b194b4634263a16391a2436161302130321021a96398619860848193a163816391a26582603240313260613093b843b86398b3a793b643a682a5a685a385a285a6846084a16365826130a6b984b984a963b8b4a853a8b3a782a5a295a985a385a684)) = box12077_4_gram3_run0 := by decide +kernel

private def box12077_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram3_run0.bind (run row12077Orientation.signs 27 0xa63232412130321042a921a943b8a1b732a6a685b194b4634263a16391a2436161302130321021a96398619860848193a163816391a2))).map Grid.toRows)
private def box12077_4_gram3_run32 : Option (Grid 12) := box12077_4_gram3_run32Rows.map Grid.ofRows
private theorem box12077_4_gram3_run32_eq : (box12077_4_gram3_run0.bind (run row12077Orientation.signs 27 0xa63232412130321042a921a943b8a1b732a6a685b194b4634263a16391a2436161302130321021a96398619860848193a163816391a2)) = box12077_4_gram3_run32 := by decide +kernel

private theorem box12077_4_gram3_run : box12077_4_gram2_left.bind (run row12077Orientation.signs 59 0xa63232412130321042a921a943b8a1b732a6a685b194b4634263a16391a2436161302130321021a96398619860848193a163816391a26582603240313260613093b843b86398b3a793b643a682a5a685a385a285a6846084a16365826130a6b984b984a963b8b4a853a8b3a782a5a295a985a385a684) = box12077_4_gram3_run32 :=
  run_from_eq row12077Orientation.signs 32 27 0xa63232412130321042a921a943b8a1b732a6a685b194b4634263a16391a2436161302130321021a96398619860848193a163816391a26582603240313260613093b843b86398b3a793b643a682a5a685a385a285a6846084a16365826130a6b984b984a963b8b4a853a8b3a782a5a295a985a385a684 box12077_4_gram3_run0_eq (box12077_4_gram3_run32_eq)

def box12077_4_gram3 : Tree 12 := .close 59 0xa63232412130321042a921a943b8a1b732a6a685b194b4634263a16391a2436161302130321021a96398619860848193a163816391a26582603240313260613093b843b86398b3a793b643a682a5a685a385a285a6846084a16365826130a6b984b984a963b8b4a853a8b3a782a5a295a985a385a684
private theorem box12077_4_gram3_checked : box12077_4_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram3_run (by decide +kernel)

private def box12077_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram2_right.bind (run row12077Orientation.signs 4 0x84a6a685a385a285))).map Grid.toRows)
private def box12077_4_gram4_run0 : Option (Grid 12) := box12077_4_gram4_run0Rows.map Grid.ofRows
private theorem box12077_4_gram4_run0_eq : (box12077_4_gram2_right.bind (run row12077Orientation.signs 4 0x84a6a685a385a285)) = box12077_4_gram4_run0 := by decide +kernel

private theorem box12077_4_gram4_run : box12077_4_gram2_right.bind (run row12077Orientation.signs 4 0x84a6a685a385a285) = box12077_4_gram4_run0 :=
  box12077_4_gram4_run0_eq

private def box12077_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram4_run0 0 0 10 11 (-158702531986861) false).map Grid.toRows)
private def box12077_4_gram4_left : Option (Grid 12) := box12077_4_gram4_leftRows.map Grid.ofRows
private theorem box12077_4_gram4_left_eq : splitChild? row12077Orientation.signs box12077_4_gram4_run0 0 0 10 11 (-158702531986861) false = box12077_4_gram4_left := by decide +kernel

private def box12077_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram4_run0 0 0 10 11 (-158702531986861) true).map Grid.toRows)
private def box12077_4_gram4_right : Option (Grid 12) := box12077_4_gram4_rightRows.map Grid.ofRows
private theorem box12077_4_gram4_right_eq : splitChild? row12077Orientation.signs box12077_4_gram4_run0 0 0 10 11 (-158702531986861) true = box12077_4_gram4_right := by decide +kernel

private def box12077_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram4_left.bind (run row12077Orientation.signs 3 0xa6b8a3b7b3a7))).map Grid.toRows)
private def box12077_4_gram5_run0 : Option (Grid 12) := box12077_4_gram5_run0Rows.map Grid.ofRows
private theorem box12077_4_gram5_run0_eq : (box12077_4_gram4_left.bind (run row12077Orientation.signs 3 0xa6b8a3b7b3a7)) = box12077_4_gram5_run0 := by decide +kernel

private theorem box12077_4_gram5_run : box12077_4_gram4_left.bind (run row12077Orientation.signs 3 0xa6b8a3b7b3a7) = box12077_4_gram5_run0 :=
  box12077_4_gram5_run0_eq

private def box12077_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram5_run0 0 0 8 10 (-135236266643703) false).map Grid.toRows)
private def box12077_4_gram5_left : Option (Grid 12) := box12077_4_gram5_leftRows.map Grid.ofRows
private theorem box12077_4_gram5_left_eq : splitChild? row12077Orientation.signs box12077_4_gram5_run0 0 0 8 10 (-135236266643703) false = box12077_4_gram5_left := by decide +kernel

private def box12077_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram5_run0 0 0 8 10 (-135236266643703) true).map Grid.toRows)
private def box12077_4_gram5_right : Option (Grid 12) := box12077_4_gram5_rightRows.map Grid.ofRows
private theorem box12077_4_gram5_right_eq : splitChild? row12077Orientation.signs box12077_4_gram5_run0 0 0 8 10 (-135236266643703) true = box12077_4_gram5_right := by decide +kernel

private def box12077_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram5_left.bind (run row12077Orientation.signs 29 0x406360323241403121306320432043b842a632a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684))).map Grid.toRows)
private def box12077_4_gram6_run0 : Option (Grid 12) := box12077_4_gram6_run0Rows.map Grid.ofRows
private theorem box12077_4_gram6_run0_eq : (box12077_4_gram5_left.bind (run row12077Orientation.signs 29 0x406360323241403121306320432043b842a632a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684)) = box12077_4_gram6_run0 := by decide +kernel

private theorem box12077_4_gram6_run : box12077_4_gram5_left.bind (run row12077Orientation.signs 29 0x406360323241403121306320432043b842a632a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684) = box12077_4_gram6_run0 :=
  box12077_4_gram6_run0_eq

def box12077_4_gram6 : Tree 12 := .close 29 0x406360323241403121306320432043b842a632a64286a685a68460846583403184b963b843b8b4a853a8a3b7b3a784a643a682a5a385a285a684
private theorem box12077_4_gram6_checked : box12077_4_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram6_run (by decide +kernel)

private theorem box12077_4_gram7_run : box12077_4_gram5_right.bind (run row12077Orientation.signs 0 0x0) = box12077_4_gram5_right :=
  run_from_zero row12077Orientation.signs 0 box12077_4_gram5_right

private def box12077_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram5_right 0 0 10 11 (-182168797330019) false).map Grid.toRows)
private def box12077_4_gram7_left : Option (Grid 12) := box12077_4_gram7_leftRows.map Grid.ofRows
private theorem box12077_4_gram7_left_eq : splitChild? row12077Orientation.signs box12077_4_gram5_right 0 0 10 11 (-182168797330019) false = box12077_4_gram7_left := by decide +kernel

private def box12077_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram5_right 0 0 10 11 (-182168797330019) true).map Grid.toRows)
private def box12077_4_gram7_right : Option (Grid 12) := box12077_4_gram7_rightRows.map Grid.ofRows
private theorem box12077_4_gram7_right_eq : splitChild? row12077Orientation.signs box12077_4_gram5_right 0 0 10 11 (-182168797330019) true = box12077_4_gram7_right := by decide +kernel

private def box12077_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram7_left.bind (run row12077Orientation.signs 32 0x63212130321061b921a991b86198a1b7b1a7b1a4a16481639132b1302130321021a96198a9b7a1b7b194a194b084617476b381939183b1738163b0636130213097ba6398a9b7608460324031326097ba93b8a9b7b3a793b643a6a3b7b3a7a684608497ba74ba84b9a9b8a6b8a3b8b4a8a9b7))).map Grid.toRows)
private def box12077_4_gram8_run0 : Option (Grid 12) := box12077_4_gram8_run0Rows.map Grid.ofRows
private theorem box12077_4_gram8_run0_eq : (box12077_4_gram7_left.bind (run row12077Orientation.signs 32 0x63212130321061b921a991b86198a1b7b1a7b1a4a16481639132b1302130321021a96198a9b7a1b7b194a194b084617476b381939183b1738163b0636130213097ba6398a9b7608460324031326097ba93b8a9b7b3a793b643a6a3b7b3a7a684608497ba74ba84b9a9b8a6b8a3b8b4a8a9b7)) = box12077_4_gram8_run0 := by decide +kernel

private def box12077_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram8_run0.bind (run row12077Orientation.signs 25 0x63212130321061b921a991b86198a1b7b1a7b1a4a16481639132b1302130321021a96198a9b7a1b7b194a194b084617476b3))).map Grid.toRows)
private def box12077_4_gram8_run32 : Option (Grid 12) := box12077_4_gram8_run32Rows.map Grid.ofRows
private theorem box12077_4_gram8_run32_eq : (box12077_4_gram8_run0.bind (run row12077Orientation.signs 25 0x63212130321061b921a991b86198a1b7b1a7b1a4a16481639132b1302130321021a96198a9b7a1b7b194a194b084617476b3)) = box12077_4_gram8_run32 := by decide +kernel

private theorem box12077_4_gram8_run : box12077_4_gram7_left.bind (run row12077Orientation.signs 57 0x63212130321061b921a991b86198a1b7b1a7b1a4a16481639132b1302130321021a96198a9b7a1b7b194a194b084617476b381939183b1738163b0636130213097ba6398a9b7608460324031326097ba93b8a9b7b3a793b643a6a3b7b3a7a684608497ba74ba84b9a9b8a6b8a3b8b4a8a9b7) = box12077_4_gram8_run32 :=
  run_from_eq row12077Orientation.signs 32 25 0x63212130321061b921a991b86198a1b7b1a7b1a4a16481639132b1302130321021a96198a9b7a1b7b194a194b084617476b381939183b1738163b0636130213097ba6398a9b7608460324031326097ba93b8a9b7b3a793b643a6a3b7b3a7a684608497ba74ba84b9a9b8a6b8a3b8b4a8a9b7 box12077_4_gram8_run0_eq (box12077_4_gram8_run32_eq)

def box12077_4_gram8 : Tree 12 := .close 57 0x63212130321061b921a991b86198a1b7b1a7b1a4a16481639132b1302130321021a96198a9b7a1b7b194a194b084617476b381939183b1738163b0636130213097ba6398a9b7608460324031326097ba93b8a9b7b3a793b643a6a3b7b3a7a684608497ba74ba84b9a9b8a6b8a3b8b4a8a9b7
private theorem box12077_4_gram8_checked : box12077_4_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram8_run (by decide +kernel)

private def box12077_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram7_right.bind (run row12077Orientation.signs 32 0x6532324121304320321065b8b5a8219792b643a642a632a6b586b286a685a2854031213065a843a682a632a6a68565a372a9a6b853a8a3b7b3a797baa6b9a9b8))).map Grid.toRows)
private def box12077_4_gram9_run0 : Option (Grid 12) := box12077_4_gram9_run0Rows.map Grid.ofRows
private theorem box12077_4_gram9_run0_eq : (box12077_4_gram7_right.bind (run row12077Orientation.signs 32 0x6532324121304320321065b8b5a8219792b643a642a632a6b586b286a685a2854031213065a843a682a632a6a68565a372a9a6b853a8a3b7b3a797baa6b9a9b8)) = box12077_4_gram9_run0 := by decide +kernel

private theorem box12077_4_gram9_run : box12077_4_gram7_right.bind (run row12077Orientation.signs 32 0x6532324121304320321065b8b5a8219792b643a642a632a6b586b286a685a2854031213065a843a682a632a6a68565a372a9a6b853a8a3b7b3a797baa6b9a9b8) = box12077_4_gram9_run0 :=
  box12077_4_gram9_run0_eq

def box12077_4_gram9 : Tree 12 := .close 32 0x6532324121304320321065b8b5a8219792b643a642a632a6b586b286a685a2854031213065a843a682a632a6a68565a372a9a6b853a8a3b7b3a797baa6b9a9b8
private theorem box12077_4_gram9_checked : box12077_4_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram9_run (by decide +kernel)

def box12077_4_gram7 : Tree 12 := .split 0 0x0 10 11 (-182168797330019) box12077_4_gram8 box12077_4_gram9
private theorem box12077_4_gram7_checked : box12077_4_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram7_run box12077_4_gram7_left_eq box12077_4_gram7_right_eq box12077_4_gram8_checked box12077_4_gram9_checked

def box12077_4_gram5 : Tree 12 := .split 3 0xa6b8a3b7b3a7 8 10 (-135236266643703) box12077_4_gram6 box12077_4_gram7
private theorem box12077_4_gram5_checked : box12077_4_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram5_run box12077_4_gram5_left_eq box12077_4_gram5_right_eq box12077_4_gram6_checked box12077_4_gram7_checked

private def box12077_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_4_gram10_run0 : Option (Grid 12) := box12077_4_gram10_run0Rows.map Grid.ofRows
private theorem box12077_4_gram10_run0_eq : (box12077_4_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_4_gram10_run0 := by decide +kernel

private theorem box12077_4_gram10_run : box12077_4_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_4_gram10_run0 :=
  box12077_4_gram10_run0_eq

private def box12077_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram10_run0 0 0 8 10 (-135236266643703) false).map Grid.toRows)
private def box12077_4_gram10_left : Option (Grid 12) := box12077_4_gram10_leftRows.map Grid.ofRows
private theorem box12077_4_gram10_left_eq : splitChild? row12077Orientation.signs box12077_4_gram10_run0 0 0 8 10 (-135236266643703) false = box12077_4_gram10_left := by decide +kernel

private def box12077_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram10_run0 0 0 8 10 (-135236266643703) true).map Grid.toRows)
private def box12077_4_gram10_right : Option (Grid 12) := box12077_4_gram10_rightRows.map Grid.ofRows
private theorem box12077_4_gram10_right_eq : splitChild? row12077Orientation.signs box12077_4_gram10_run0 0 0 8 10 (-135236266643703) true = box12077_4_gram10_right := by decide +kernel

private def box12077_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram10_left.bind (run row12077Orientation.signs 32 0x312021a9329882b6a164a16361a2b2a8619882b6a685816391a26130213065a8b2a8329882b6a6856084a1636582603240313260b2a8329882b660846183b2a8639882b684a643a6a6858193658293b8b2a893b682b6a6b9b2a9a9b863b8b3a782a5a385a285))).map Grid.toRows)
private def box12077_4_gram11_run0 : Option (Grid 12) := box12077_4_gram11_run0Rows.map Grid.ofRows
private theorem box12077_4_gram11_run0_eq : (box12077_4_gram10_left.bind (run row12077Orientation.signs 32 0x312021a9329882b6a164a16361a2b2a8619882b6a685816391a26130213065a8b2a8329882b6a6856084a1636582603240313260b2a8329882b660846183b2a8639882b684a643a6a6858193658293b8b2a893b682b6a6b9b2a9a9b863b8b3a782a5a385a285)) = box12077_4_gram11_run0 := by decide +kernel

private def box12077_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram11_run0.bind (run row12077Orientation.signs 19 0x312021a9329882b6a164a16361a2b2a8619882b6a685816391a26130213065a8b2a8329882b6))).map Grid.toRows)
private def box12077_4_gram11_run32 : Option (Grid 12) := box12077_4_gram11_run32Rows.map Grid.ofRows
private theorem box12077_4_gram11_run32_eq : (box12077_4_gram11_run0.bind (run row12077Orientation.signs 19 0x312021a9329882b6a164a16361a2b2a8619882b6a685816391a26130213065a8b2a8329882b6)) = box12077_4_gram11_run32 := by decide +kernel

private theorem box12077_4_gram11_run : box12077_4_gram10_left.bind (run row12077Orientation.signs 51 0x312021a9329882b6a164a16361a2b2a8619882b6a685816391a26130213065a8b2a8329882b6a6856084a1636582603240313260b2a8329882b660846183b2a8639882b684a643a6a6858193658293b8b2a893b682b6a6b9b2a9a9b863b8b3a782a5a385a285) = box12077_4_gram11_run32 :=
  run_from_eq row12077Orientation.signs 32 19 0x312021a9329882b6a164a16361a2b2a8619882b6a685816391a26130213065a8b2a8329882b6a6856084a1636582603240313260b2a8329882b660846183b2a8639882b684a643a6a6858193658293b8b2a893b682b6a6b9b2a9a9b863b8b3a782a5a385a285 box12077_4_gram11_run0_eq (box12077_4_gram11_run32_eq)

def box12077_4_gram11 : Tree 12 := .close 51 0x312021a9329882b6a164a16361a2b2a8619882b6a685816391a26130213065a8b2a8329882b6a6856084a1636582603240313260b2a8329882b660846183b2a8639882b684a643a6a6858193658293b8b2a893b682b6a6b9b2a9a9b863b8b3a782a5a385a285
private theorem box12077_4_gram11_checked : box12077_4_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram11_run (by decide +kernel)

private def box12077_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram10_right.bind (run row12077Orientation.signs 6 0xb9a6a986a685658282a6a6b8))).map Grid.toRows)
private def box12077_4_gram12_run0 : Option (Grid 12) := box12077_4_gram12_run0Rows.map Grid.ofRows
private theorem box12077_4_gram12_run0_eq : (box12077_4_gram10_right.bind (run row12077Orientation.signs 6 0xb9a6a986a685658282a6a6b8)) = box12077_4_gram12_run0 := by decide +kernel

private theorem box12077_4_gram12_run : box12077_4_gram10_right.bind (run row12077Orientation.signs 6 0xb9a6a986a685658282a6a6b8) = box12077_4_gram12_run0 :=
  box12077_4_gram12_run0_eq

def box12077_4_gram12 : Tree 12 := .close 6 0xb9a6a986a685658282a6a6b8
private theorem box12077_4_gram12_checked : box12077_4_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram12_run (by decide +kernel)

def box12077_4_gram10 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-135236266643703) box12077_4_gram11 box12077_4_gram12
private theorem box12077_4_gram10_checked : box12077_4_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram10_run box12077_4_gram10_left_eq box12077_4_gram10_right_eq box12077_4_gram11_checked box12077_4_gram12_checked

def box12077_4_gram4 : Tree 12 := .split 4 0x84a6a685a385a285 10 11 (-158702531986861) box12077_4_gram5 box12077_4_gram10
private theorem box12077_4_gram4_checked : box12077_4_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram4_run box12077_4_gram4_left_eq box12077_4_gram4_right_eq box12077_4_gram5_checked box12077_4_gram10_checked

def box12077_4_gram2 : Tree 12 := .split 1 0xa3b7 8 10 (-158702531986861) box12077_4_gram3 box12077_4_gram4
private theorem box12077_4_gram2_checked : box12077_4_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram2_run box12077_4_gram2_left_eq box12077_4_gram2_right_eq box12077_4_gram3_checked box12077_4_gram4_checked

private def box12077_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram1_right.bind (run row12077Orientation.signs 32 0x52b8b5a8ba98a9b682b6a8b5ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286a295ba85b5926582b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8))).map Grid.toRows)
private def box12077_4_gram13_run0 : Option (Grid 12) := box12077_4_gram13_run0Rows.map Grid.ofRows
private theorem box12077_4_gram13_run0_eq : (box12077_4_gram1_right.bind (run row12077Orientation.signs 32 0x52b8b5a8ba98a9b682b6a8b5ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286a295ba85b5926582b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8)) = box12077_4_gram13_run0 := by decide +kernel

private theorem box12077_4_gram13_run : box12077_4_gram1_right.bind (run row12077Orientation.signs 32 0x52b8b5a8ba98a9b682b6a8b5ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286a295ba85b5926582b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8) = box12077_4_gram13_run0 :=
  box12077_4_gram13_run0_eq

def box12077_4_gram13 : Tree 12 := .close 32 0x52b8b5a8ba98a9b682b6a8b5ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286a295ba85b5926582b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8
private theorem box12077_4_gram13_checked : box12077_4_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram13_run (by decide +kernel)

def box12077_4_gram1 : Tree 12 := .split 1 0xa285 10 11 (-111770001300544) box12077_4_gram2 box12077_4_gram13
theorem box12077_4_gram1_checked : box12077_4_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram1_run box12077_4_gram1_left_eq box12077_4_gram1_right_eq box12077_4_gram2_checked box12077_4_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
