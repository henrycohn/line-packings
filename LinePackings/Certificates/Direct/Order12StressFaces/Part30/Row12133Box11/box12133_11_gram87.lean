module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

/-! # Gram checks for row 12133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram86_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_11_gram87_run0 : Option (Grid 12) := box12133_11_gram87_run0Rows.map Grid.ofRows
private theorem box12133_11_gram87_run0_eq : (box12133_11_gram86_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_11_gram87_run0 := by decide +kernel

private theorem box12133_11_gram87_run : box12133_11_gram86_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_11_gram87_run0 :=
  box12133_11_gram87_run0_eq

private def box12133_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram87_run0 0 0 1 10 (48336613357174) false).map Grid.toRows)
private def box12133_11_gram87_left : Option (Grid 12) := box12133_11_gram87_leftRows.map Grid.ofRows
private theorem box12133_11_gram87_left_eq : splitChild? row12133Orientation.signs box12133_11_gram87_run0 0 0 1 10 (48336613357174) false = box12133_11_gram87_left := by decide +kernel

private def box12133_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram87_run0 0 0 1 10 (48336613357174) true).map Grid.toRows)
private def box12133_11_gram87_right : Option (Grid 12) := box12133_11_gram87_rightRows.map Grid.ofRows
private theorem box12133_11_gram87_right_eq : splitChild? row12133Orientation.signs box12133_11_gram87_run0 0 0 1 10 (48336613357174) true = box12133_11_gram87_right := by decide +kernel

private theorem box12133_11_gram88_run : box12133_11_gram87_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram87_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram87_left

private def box12133_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram87_left 0 0 1 8 (141247229609602) false).map Grid.toRows)
private def box12133_11_gram88_left : Option (Grid 12) := box12133_11_gram88_leftRows.map Grid.ofRows
private theorem box12133_11_gram88_left_eq : splitChild? row12133Orientation.signs box12133_11_gram87_left 0 0 1 8 (141247229609602) false = box12133_11_gram88_left := by decide +kernel

private def box12133_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram87_left 0 0 1 8 (141247229609602) true).map Grid.toRows)
private def box12133_11_gram88_right : Option (Grid 12) := box12133_11_gram88_rightRows.map Grid.ofRows
private theorem box12133_11_gram88_right_eq : splitChild? row12133Orientation.signs box12133_11_gram87_left 0 0 1 8 (141247229609602) true = box12133_11_gram88_right := by decide +kernel

private def box12133_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram88_left.bind (run row12133Orientation.signs 17 0x324042102130324042102130324042a1908190314210938493814381408187318031))).map Grid.toRows)
private def box12133_11_gram89_run0 : Option (Grid 12) := box12133_11_gram89_run0Rows.map Grid.ofRows
private theorem box12133_11_gram89_run0_eq : (box12133_11_gram88_left.bind (run row12133Orientation.signs 17 0x324042102130324042102130324042a1908190314210938493814381408187318031)) = box12133_11_gram89_run0 := by decide +kernel

private theorem box12133_11_gram89_run : box12133_11_gram88_left.bind (run row12133Orientation.signs 17 0x324042102130324042102130324042a1908190314210938493814381408187318031) = box12133_11_gram89_run0 :=
  box12133_11_gram89_run0_eq

private def box12133_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram89_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram89_left : Option (Grid 12) := box12133_11_gram89_leftRows.map Grid.ofRows
private theorem box12133_11_gram89_left_eq : splitChild? row12133Orientation.signs box12133_11_gram89_run0 0 0 4 8 (44501469980220) false = box12133_11_gram89_left := by decide +kernel

private def box12133_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram89_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram89_right : Option (Grid 12) := box12133_11_gram89_rightRows.map Grid.ofRows
private theorem box12133_11_gram89_right_eq : splitChild? row12133Orientation.signs box12133_11_gram89_run0 0 0 4 8 (44501469980220) true = box12133_11_gram89_right := by decide +kernel

private def box12133_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram89_left.bind (run row12133Orientation.signs 25 0x324042102130324042102130324042102130324042102130b3989381b731b5803240b498b198b09893849184908443814081))).map Grid.toRows)
private def box12133_11_gram90_run0 : Option (Grid 12) := box12133_11_gram90_run0Rows.map Grid.ofRows
private theorem box12133_11_gram90_run0_eq : (box12133_11_gram89_left.bind (run row12133Orientation.signs 25 0x324042102130324042102130324042102130324042102130b3989381b731b5803240b498b198b09893849184908443814081)) = box12133_11_gram90_run0 := by decide +kernel

private theorem box12133_11_gram90_run : box12133_11_gram89_left.bind (run row12133Orientation.signs 25 0x324042102130324042102130324042102130324042102130b3989381b731b5803240b498b198b09893849184908443814081) = box12133_11_gram90_run0 :=
  box12133_11_gram90_run0_eq

private def box12133_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram90_run0 0 0 1 10 (36916291881136) false).map Grid.toRows)
private def box12133_11_gram90_left : Option (Grid 12) := box12133_11_gram90_leftRows.map Grid.ofRows
private theorem box12133_11_gram90_left_eq : splitChild? row12133Orientation.signs box12133_11_gram90_run0 0 0 1 10 (36916291881136) false = box12133_11_gram90_left := by decide +kernel

private def box12133_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram90_run0 0 0 1 10 (36916291881136) true).map Grid.toRows)
private def box12133_11_gram90_right : Option (Grid 12) := box12133_11_gram90_rightRows.map Grid.ofRows
private theorem box12133_11_gram90_right_eq : splitChild? row12133Orientation.signs box12133_11_gram90_run0 0 0 1 10 (36916291881136) true = box12133_11_gram90_right := by decide +kernel

private def box12133_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram90_left.bind (run row12133Orientation.signs 32 0x20b660b26072b062b2a170a1a27172b6a285a0736072a3b1b7a1b2a1ba71a871a27172b6a28587b370b3b7a1ba81a871b2718240421072b687b3b7a1ba81ba41a841a041b2312130))).map Grid.toRows)
private def box12133_11_gram91_run0 : Option (Grid 12) := box12133_11_gram91_run0Rows.map Grid.ofRows
private theorem box12133_11_gram91_run0_eq : (box12133_11_gram90_left.bind (run row12133Orientation.signs 32 0x20b660b26072b062b2a170a1a27172b6a285a0736072a3b1b7a1b2a1ba71a871a27172b6a28587b370b3b7a1ba81a871b2718240421072b687b3b7a1ba81ba41a841a041b2312130)) = box12133_11_gram91_run0 := by decide +kernel

private def box12133_11_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram91_run0.bind (run row12133Orientation.signs 4 0x20b660b26072b062))).map Grid.toRows)
private def box12133_11_gram91_run32 : Option (Grid 12) := box12133_11_gram91_run32Rows.map Grid.ofRows
private theorem box12133_11_gram91_run32_eq : (box12133_11_gram91_run0.bind (run row12133Orientation.signs 4 0x20b660b26072b062)) = box12133_11_gram91_run32 := by decide +kernel

private theorem box12133_11_gram91_run : box12133_11_gram90_left.bind (run row12133Orientation.signs 36 0x20b660b26072b062b2a170a1a27172b6a285a0736072a3b1b7a1b2a1ba71a871a27172b6a28587b370b3b7a1ba81a871b2718240421072b687b3b7a1ba81ba41a841a041b2312130) = box12133_11_gram91_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x20b660b26072b062b2a170a1a27172b6a285a0736072a3b1b7a1b2a1ba71a871a27172b6a28587b370b3b7a1ba81a871b2718240421072b687b3b7a1ba81ba41a841a041b2312130 box12133_11_gram91_run0_eq (box12133_11_gram91_run32_eq)

def box12133_11_gram91 : Tree 12 := .close 36 0x20b660b26072b062b2a170a1a27172b6a285a0736072a3b1b7a1b2a1ba71a871a27172b6a28587b370b3b7a1ba81a871b2718240421072b687b3b7a1ba81ba41a841a041b2312130
private theorem box12133_11_gram91_checked : box12133_11_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram91_run (by decide +kernel)

private def box12133_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram90_right.bind (run row12133Orientation.signs 9 0x824042102130ba7132404210ba81a8412130))).map Grid.toRows)
private def box12133_11_gram92_run0 : Option (Grid 12) := box12133_11_gram92_run0Rows.map Grid.ofRows
private theorem box12133_11_gram92_run0_eq : (box12133_11_gram90_right.bind (run row12133Orientation.signs 9 0x824042102130ba7132404210ba81a8412130)) = box12133_11_gram92_run0 := by decide +kernel

private theorem box12133_11_gram92_run : box12133_11_gram90_right.bind (run row12133Orientation.signs 9 0x824042102130ba7132404210ba81a8412130) = box12133_11_gram92_run0 :=
  box12133_11_gram92_run0_eq

private def box12133_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram92_run0 0 0 1 8 (130084915540918) false).map Grid.toRows)
private def box12133_11_gram92_left : Option (Grid 12) := box12133_11_gram92_leftRows.map Grid.ofRows
private theorem box12133_11_gram92_left_eq : splitChild? row12133Orientation.signs box12133_11_gram92_run0 0 0 1 8 (130084915540918) false = box12133_11_gram92_left := by decide +kernel

private def box12133_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram92_run0 0 0 1 8 (130084915540918) true).map Grid.toRows)
private def box12133_11_gram92_right : Option (Grid 12) := box12133_11_gram92_rightRows.map Grid.ofRows
private theorem box12133_11_gram92_right_eq : splitChild? row12133Orientation.signs box12133_11_gram92_run0 0 0 1 8 (130084915540918) true = box12133_11_gram92_right := by decide +kernel

private def box12133_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram92_left.bind (run row12133Orientation.signs 11 0xb0626032b23132404210b09842b34381908140818031))).map Grid.toRows)
private def box12133_11_gram93_run0 : Option (Grid 12) := box12133_11_gram93_run0Rows.map Grid.ofRows
private theorem box12133_11_gram93_run0_eq : (box12133_11_gram92_left.bind (run row12133Orientation.signs 11 0xb0626032b23132404210b09842b34381908140818031)) = box12133_11_gram93_run0 := by decide +kernel

private theorem box12133_11_gram93_run : box12133_11_gram92_left.bind (run row12133Orientation.signs 11 0xb0626032b23132404210b09842b34381908140818031) = box12133_11_gram93_run0 :=
  box12133_11_gram93_run0_eq

def box12133_11_gram93 : Tree 12 := .close 11 0xb0626032b23132404210b09842b34381908140818031
private theorem box12133_11_gram93_checked : box12133_11_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram92_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram93_run (by decide +kernel)

private def box12133_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram92_right.bind (run row12133Orientation.signs 26 0xb07660b2b0626032b231324021304210321021bab398b198b098ba85a28593849184908442b3b4819381438190814081a8418031))).map Grid.toRows)
private def box12133_11_gram94_run0 : Option (Grid 12) := box12133_11_gram94_run0Rows.map Grid.ofRows
private theorem box12133_11_gram94_run0_eq : (box12133_11_gram92_right.bind (run row12133Orientation.signs 26 0xb07660b2b0626032b231324021304210321021bab398b198b098ba85a28593849184908442b3b4819381438190814081a8418031)) = box12133_11_gram94_run0 := by decide +kernel

private theorem box12133_11_gram94_run : box12133_11_gram92_right.bind (run row12133Orientation.signs 26 0xb07660b2b0626032b231324021304210321021bab398b198b098ba85a28593849184908442b3b4819381438190814081a8418031) = box12133_11_gram94_run0 :=
  box12133_11_gram94_run0_eq

def box12133_11_gram94 : Tree 12 := .close 26 0xb07660b2b0626032b231324021304210321021bab398b198b098ba85a28593849184908442b3b4819381438190814081a8418031
private theorem box12133_11_gram94_checked : box12133_11_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram92_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram94_run (by decide +kernel)

def box12133_11_gram92 : Tree 12 := .split 9 0x824042102130ba7132404210ba81a8412130 1 8 (130084915540918) box12133_11_gram93 box12133_11_gram94
private theorem box12133_11_gram92_checked : box12133_11_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram90_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram92_run box12133_11_gram92_left_eq box12133_11_gram92_right_eq box12133_11_gram93_checked box12133_11_gram94_checked

def box12133_11_gram90 : Tree 12 := .split 25 0x324042102130324042102130324042102130324042102130b3989381b731b5803240b498b198b09893849184908443814081 1 10 (36916291881136) box12133_11_gram91 box12133_11_gram92
private theorem box12133_11_gram90_checked : box12133_11_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram89_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram90_run box12133_11_gram90_left_eq box12133_11_gram90_right_eq box12133_11_gram91_checked box12133_11_gram92_checked

private def box12133_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram89_right.bind (run row12133Orientation.signs 20 0x103232b121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130))).map Grid.toRows)
private def box12133_11_gram95_run0 : Option (Grid 12) := box12133_11_gram95_run0Rows.map Grid.ofRows
private theorem box12133_11_gram95_run0_eq : (box12133_11_gram89_right.bind (run row12133Orientation.signs 20 0x103232b121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130)) = box12133_11_gram95_run0 := by decide +kernel

private theorem box12133_11_gram95_run : box12133_11_gram89_right.bind (run row12133Orientation.signs 20 0x103232b121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130) = box12133_11_gram95_run0 :=
  box12133_11_gram95_run0_eq

def box12133_11_gram95 : Tree 12 := .close 20 0x103232b121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130
private theorem box12133_11_gram95_checked : box12133_11_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram89_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram95_run (by decide +kernel)

def box12133_11_gram89 : Tree 12 := .split 17 0x324042102130324042102130324042a1908190314210938493814381408187318031 4 8 (44501469980220) box12133_11_gram90 box12133_11_gram95
private theorem box12133_11_gram89_checked : box12133_11_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram88_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram89_run box12133_11_gram89_left_eq box12133_11_gram89_right_eq box12133_11_gram90_checked box12133_11_gram95_checked

private def box12133_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram88_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_11_gram96_run0 : Option (Grid 12) := box12133_11_gram96_run0Rows.map Grid.ofRows
private theorem box12133_11_gram96_run0_eq : (box12133_11_gram88_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_11_gram96_run0 := by decide +kernel

private theorem box12133_11_gram96_run : box12133_11_gram88_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_11_gram96_run0 :=
  box12133_11_gram96_run0_eq

private def box12133_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram96_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram96_left : Option (Grid 12) := box12133_11_gram96_leftRows.map Grid.ofRows
private theorem box12133_11_gram96_left_eq : splitChild? row12133Orientation.signs box12133_11_gram96_run0 0 0 4 8 (44501469980220) false = box12133_11_gram96_left := by decide +kernel

private def box12133_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram96_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram96_right : Option (Grid 12) := box12133_11_gram96_rightRows.map Grid.ofRows
private theorem box12133_11_gram96_right_eq : splitChild? row12133Orientation.signs box12133_11_gram96_run0 0 0 4 8 (44501469980220) true = box12133_11_gram96_right := by decide +kernel

private def box12133_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram96_left.bind (run row12133Orientation.signs 5 0x90314031b19891844381))).map Grid.toRows)
private def box12133_11_gram97_run0 : Option (Grid 12) := box12133_11_gram97_run0Rows.map Grid.ofRows
private theorem box12133_11_gram97_run0_eq : (box12133_11_gram96_left.bind (run row12133Orientation.signs 5 0x90314031b19891844381)) = box12133_11_gram97_run0 := by decide +kernel

private theorem box12133_11_gram97_run : box12133_11_gram96_left.bind (run row12133Orientation.signs 5 0x90314031b19891844381) = box12133_11_gram97_run0 :=
  box12133_11_gram97_run0_eq

private def box12133_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram97_run0 0 0 1 10 (36916291881136) false).map Grid.toRows)
private def box12133_11_gram97_left : Option (Grid 12) := box12133_11_gram97_leftRows.map Grid.ofRows
private theorem box12133_11_gram97_left_eq : splitChild? row12133Orientation.signs box12133_11_gram97_run0 0 0 1 10 (36916291881136) false = box12133_11_gram97_left := by decide +kernel

private def box12133_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram97_run0 0 0 1 10 (36916291881136) true).map Grid.toRows)
private def box12133_11_gram97_right : Option (Grid 12) := box12133_11_gram97_rightRows.map Grid.ofRows
private theorem box12133_11_gram97_right_eq : splitChild? row12133Orientation.signs box12133_11_gram97_run0 0 0 1 10 (36916291881136) true = box12133_11_gram97_right := by decide +kernel

private def box12133_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram97_left.bind (run row12133Orientation.signs 3 0x42a1ba81a841))).map Grid.toRows)
private def box12133_11_gram98_run0 : Option (Grid 12) := box12133_11_gram98_run0Rows.map Grid.ofRows
private theorem box12133_11_gram98_run0_eq : (box12133_11_gram97_left.bind (run row12133Orientation.signs 3 0x42a1ba81a841)) = box12133_11_gram98_run0 := by decide +kernel

private theorem box12133_11_gram98_run : box12133_11_gram97_left.bind (run row12133Orientation.signs 3 0x42a1ba81a841) = box12133_11_gram98_run0 :=
  box12133_11_gram98_run0_eq

private def box12133_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram98_run0 0 0 1 8 (152409543678286) false).map Grid.toRows)
private def box12133_11_gram98_left : Option (Grid 12) := box12133_11_gram98_leftRows.map Grid.ofRows
private theorem box12133_11_gram98_left_eq : splitChild? row12133Orientation.signs box12133_11_gram98_run0 0 0 1 8 (152409543678286) false = box12133_11_gram98_left := by decide +kernel

private def box12133_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram98_run0 0 0 1 8 (152409543678286) true).map Grid.toRows)
private def box12133_11_gram98_right : Option (Grid 12) := box12133_11_gram98_rightRows.map Grid.ofRows
private theorem box12133_11_gram98_right_eq : splitChild? row12133Orientation.signs box12133_11_gram98_run0 0 0 1 8 (152409543678286) true = box12133_11_gram98_right := by decide +kernel

private def box12133_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram98_left.bind (run row12133Orientation.signs 27 0x218021308210321082a521b3a2b1ba712130321021b772b6b7a6b7a1ba71ba41b731b23132404210b398b198938493814081a8418031))).map Grid.toRows)
private def box12133_11_gram99_run0 : Option (Grid 12) := box12133_11_gram99_run0Rows.map Grid.ofRows
private theorem box12133_11_gram99_run0_eq : (box12133_11_gram98_left.bind (run row12133Orientation.signs 27 0x218021308210321082a521b3a2b1ba712130321021b772b6b7a6b7a1ba71ba41b731b23132404210b398b198938493814081a8418031)) = box12133_11_gram99_run0 := by decide +kernel

private theorem box12133_11_gram99_run : box12133_11_gram98_left.bind (run row12133Orientation.signs 27 0x218021308210321082a521b3a2b1ba712130321021b772b6b7a6b7a1ba71ba41b731b23132404210b398b198938493814081a8418031) = box12133_11_gram99_run0 :=
  box12133_11_gram99_run0_eq

def box12133_11_gram99 : Tree 12 := .close 27 0x218021308210321082a521b3a2b1ba712130321021b772b6b7a6b7a1ba71ba41b731b23132404210b398b198938493814081a8418031
private theorem box12133_11_gram99_checked : box12133_11_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram98_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram99_run (by decide +kernel)

private def box12133_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram98_right.bind (run row12133Orientation.signs 21 0xb3212130321021b33240421042b3b493324021304210b39840313240b198938491849381438140818031))).map Grid.toRows)
private def box12133_11_gram100_run0 : Option (Grid 12) := box12133_11_gram100_run0Rows.map Grid.ofRows
private theorem box12133_11_gram100_run0_eq : (box12133_11_gram98_right.bind (run row12133Orientation.signs 21 0xb3212130321021b33240421042b3b493324021304210b39840313240b198938491849381438140818031)) = box12133_11_gram100_run0 := by decide +kernel

private theorem box12133_11_gram100_run : box12133_11_gram98_right.bind (run row12133Orientation.signs 21 0xb3212130321021b33240421042b3b493324021304210b39840313240b198938491849381438140818031) = box12133_11_gram100_run0 :=
  box12133_11_gram100_run0_eq

def box12133_11_gram100 : Tree 12 := .close 21 0xb3212130321021b33240421042b3b493324021304210b39840313240b198938491849381438140818031
private theorem box12133_11_gram100_checked : box12133_11_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram98_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram100_run (by decide +kernel)

def box12133_11_gram98 : Tree 12 := .split 3 0x42a1ba81a841 1 8 (152409543678286) box12133_11_gram99 box12133_11_gram100
private theorem box12133_11_gram98_checked : box12133_11_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram97_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram98_run box12133_11_gram98_left_eq box12133_11_gram98_right_eq box12133_11_gram99_checked box12133_11_gram100_checked

private def box12133_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram97_right.bind (run row12133Orientation.signs 3 0x42a1ba81a841))).map Grid.toRows)
private def box12133_11_gram101_run0 : Option (Grid 12) := box12133_11_gram101_run0Rows.map Grid.ofRows
private theorem box12133_11_gram101_run0_eq : (box12133_11_gram97_right.bind (run row12133Orientation.signs 3 0x42a1ba81a841)) = box12133_11_gram101_run0 := by decide +kernel

private theorem box12133_11_gram101_run : box12133_11_gram97_right.bind (run row12133Orientation.signs 3 0x42a1ba81a841) = box12133_11_gram101_run0 :=
  box12133_11_gram101_run0_eq

private def box12133_11_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram101_run0 0 0 1 8 (152409543678286) false).map Grid.toRows)
private def box12133_11_gram101_left : Option (Grid 12) := box12133_11_gram101_leftRows.map Grid.ofRows
private theorem box12133_11_gram101_left_eq : splitChild? row12133Orientation.signs box12133_11_gram101_run0 0 0 1 8 (152409543678286) false = box12133_11_gram101_left := by decide +kernel

private def box12133_11_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram101_run0 0 0 1 8 (152409543678286) true).map Grid.toRows)
private def box12133_11_gram101_right : Option (Grid 12) := box12133_11_gram101_rightRows.map Grid.ofRows
private theorem box12133_11_gram101_right_eq : splitChild? row12133Orientation.signs box12133_11_gram101_run0 0 0 1 8 (152409543678286) true = box12133_11_gram101_right := by decide +kernel

private def box12133_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram101_left.bind (run row12133Orientation.signs 32 0x2180213082a521b38243a2b1a271324021304210321021b772b6ba8542b3b7a1b5a1b23132402130ba8542b35183b481ba71b731b5805380b28032404210b3985398b198b09893849381438190814081a8418031))).map Grid.toRows)
private def box12133_11_gram102_run0 : Option (Grid 12) := box12133_11_gram102_run0Rows.map Grid.ofRows
private theorem box12133_11_gram102_run0_eq : (box12133_11_gram101_left.bind (run row12133Orientation.signs 32 0x2180213082a521b38243a2b1a271324021304210321021b772b6ba8542b3b7a1b5a1b23132402130ba8542b35183b481ba71b731b5805380b28032404210b3985398b198b09893849381438190814081a8418031)) = box12133_11_gram102_run0 := by decide +kernel

private def box12133_11_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram102_run0.bind (run row12133Orientation.signs 10 0x2180213082a521b38243a2b1a271324021304210))).map Grid.toRows)
private def box12133_11_gram102_run32 : Option (Grid 12) := box12133_11_gram102_run32Rows.map Grid.ofRows
private theorem box12133_11_gram102_run32_eq : (box12133_11_gram102_run0.bind (run row12133Orientation.signs 10 0x2180213082a521b38243a2b1a271324021304210)) = box12133_11_gram102_run32 := by decide +kernel

private theorem box12133_11_gram102_run : box12133_11_gram101_left.bind (run row12133Orientation.signs 42 0x2180213082a521b38243a2b1a271324021304210321021b772b6ba8542b3b7a1b5a1b23132402130ba8542b35183b481ba71b731b5805380b28032404210b3985398b198b09893849381438190814081a8418031) = box12133_11_gram102_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0x2180213082a521b38243a2b1a271324021304210321021b772b6ba8542b3b7a1b5a1b23132402130ba8542b35183b481ba71b731b5805380b28032404210b3985398b198b09893849381438190814081a8418031 box12133_11_gram102_run0_eq (box12133_11_gram102_run32_eq)

def box12133_11_gram102 : Tree 12 := .close 42 0x2180213082a521b38243a2b1a271324021304210321021b772b6ba8542b3b7a1b5a1b23132402130ba8542b35183b481ba71b731b5805380b28032404210b3985398b198b09893849381438190814081a8418031
private theorem box12133_11_gram102_checked : box12133_11_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram101_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram102_run (by decide +kernel)

private def box12133_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram101_right.bind (run row12133Orientation.signs 30 0x715275a12130321021ba72b6b7a1b2a1ba51a251213051a9ba855183a941b731b5805380324051b85398b198b0989184ba81938190814081a8418031))).map Grid.toRows)
private def box12133_11_gram103_run0 : Option (Grid 12) := box12133_11_gram103_run0Rows.map Grid.ofRows
private theorem box12133_11_gram103_run0_eq : (box12133_11_gram101_right.bind (run row12133Orientation.signs 30 0x715275a12130321021ba72b6b7a1b2a1ba51a251213051a9ba855183a941b731b5805380324051b85398b198b0989184ba81938190814081a8418031)) = box12133_11_gram103_run0 := by decide +kernel

private theorem box12133_11_gram103_run : box12133_11_gram101_right.bind (run row12133Orientation.signs 30 0x715275a12130321021ba72b6b7a1b2a1ba51a251213051a9ba855183a941b731b5805380324051b85398b198b0989184ba81938190814081a8418031) = box12133_11_gram103_run0 :=
  box12133_11_gram103_run0_eq

def box12133_11_gram103 : Tree 12 := .close 30 0x715275a12130321021ba72b6b7a1b2a1ba51a251213051a9ba855183a941b731b5805380324051b85398b198b0989184ba81938190814081a8418031
private theorem box12133_11_gram103_checked : box12133_11_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram101_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram103_run (by decide +kernel)

def box12133_11_gram101 : Tree 12 := .split 3 0x42a1ba81a841 1 8 (152409543678286) box12133_11_gram102 box12133_11_gram103
private theorem box12133_11_gram101_checked : box12133_11_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram97_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram101_run box12133_11_gram101_left_eq box12133_11_gram101_right_eq box12133_11_gram102_checked box12133_11_gram103_checked

def box12133_11_gram97 : Tree 12 := .split 5 0x90314031b19891844381 1 10 (36916291881136) box12133_11_gram98 box12133_11_gram101
private theorem box12133_11_gram97_checked : box12133_11_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram96_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram97_run box12133_11_gram97_left_eq box12133_11_gram97_right_eq box12133_11_gram98_checked box12133_11_gram101_checked

private def box12133_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram96_right.bind (run row12133Orientation.signs 12 0x54b887b3b580b384b184b084b4985398b198938443814081))).map Grid.toRows)
private def box12133_11_gram104_run0 : Option (Grid 12) := box12133_11_gram104_run0Rows.map Grid.ofRows
private theorem box12133_11_gram104_run0_eq : (box12133_11_gram96_right.bind (run row12133Orientation.signs 12 0x54b887b3b580b384b184b084b4985398b198938443814081)) = box12133_11_gram104_run0 := by decide +kernel

private theorem box12133_11_gram104_run : box12133_11_gram96_right.bind (run row12133Orientation.signs 12 0x54b887b3b580b384b184b084b4985398b198938443814081) = box12133_11_gram104_run0 :=
  box12133_11_gram104_run0_eq

private def box12133_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram104_run0 0 0 1 10 (36916291881136) false).map Grid.toRows)
private def box12133_11_gram104_left : Option (Grid 12) := box12133_11_gram104_leftRows.map Grid.ofRows
private theorem box12133_11_gram104_left_eq : splitChild? row12133Orientation.signs box12133_11_gram104_run0 0 0 1 10 (36916291881136) false = box12133_11_gram104_left := by decide +kernel

private def box12133_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram104_run0 0 0 1 10 (36916291881136) true).map Grid.toRows)
private def box12133_11_gram104_right : Option (Grid 12) := box12133_11_gram104_rightRows.map Grid.ofRows
private theorem box12133_11_gram104_right_eq : splitChild? row12133Orientation.signs box12133_11_gram104_run0 0 0 1 10 (36916291881136) true = box12133_11_gram104_right := by decide +kernel

private def box12133_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram104_left.bind (run row12133Orientation.signs 19 0x87b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba8442a1a871ba41a841))).map Grid.toRows)
private def box12133_11_gram105_run0 : Option (Grid 12) := box12133_11_gram105_run0Rows.map Grid.ofRows
private theorem box12133_11_gram105_run0_eq : (box12133_11_gram104_left.bind (run row12133Orientation.signs 19 0x87b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba8442a1a871ba41a841)) = box12133_11_gram105_run0 := by decide +kernel

private theorem box12133_11_gram105_run : box12133_11_gram104_left.bind (run row12133Orientation.signs 19 0x87b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba8442a1a871ba41a841) = box12133_11_gram105_run0 :=
  box12133_11_gram105_run0_eq

private def box12133_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram105_run0 0 0 1 8 (152409543678286) false).map Grid.toRows)
private def box12133_11_gram105_left : Option (Grid 12) := box12133_11_gram105_leftRows.map Grid.ofRows
private theorem box12133_11_gram105_left_eq : splitChild? row12133Orientation.signs box12133_11_gram105_run0 0 0 1 8 (152409543678286) false = box12133_11_gram105_left := by decide +kernel

private def box12133_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram105_run0 0 0 1 8 (152409543678286) true).map Grid.toRows)
private def box12133_11_gram105_right : Option (Grid 12) := box12133_11_gram105_rightRows.map Grid.ofRows
private theorem box12133_11_gram105_right_eq : splitChild? row12133Orientation.signs box12133_11_gram105_run0 0 0 1 8 (152409543678286) true = box12133_11_gram105_right := by decide +kernel

private def box12133_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram105_left.bind (run row12133Orientation.signs 13 0xb07660b3b7a1b731ba85b184b084708387a14081a871a8418031))).map Grid.toRows)
private def box12133_11_gram106_run0 : Option (Grid 12) := box12133_11_gram106_run0Rows.map Grid.ofRows
private theorem box12133_11_gram106_run0_eq : (box12133_11_gram105_left.bind (run row12133Orientation.signs 13 0xb07660b3b7a1b731ba85b184b084708387a14081a871a8418031)) = box12133_11_gram106_run0 := by decide +kernel

private theorem box12133_11_gram106_run : box12133_11_gram105_left.bind (run row12133Orientation.signs 13 0xb07660b3b7a1b731ba85b184b084708387a14081a871a8418031) = box12133_11_gram106_run0 :=
  box12133_11_gram106_run0_eq

def box12133_11_gram106 : Tree 12 := .close 13 0xb07660b3b7a1b731ba85b184b084708387a14081a871a8418031
private theorem box12133_11_gram106_checked : box12133_11_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram105_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram106_run (by decide +kernel)

private def box12133_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram105_right.bind (run row12133Orientation.signs 16 0xb3212130321021b332402140421042b3213032404210b198b384438140818031))).map Grid.toRows)
private def box12133_11_gram107_run0 : Option (Grid 12) := box12133_11_gram107_run0Rows.map Grid.ofRows
private theorem box12133_11_gram107_run0_eq : (box12133_11_gram105_right.bind (run row12133Orientation.signs 16 0xb3212130321021b332402140421042b3213032404210b198b384438140818031)) = box12133_11_gram107_run0 := by decide +kernel

private theorem box12133_11_gram107_run : box12133_11_gram105_right.bind (run row12133Orientation.signs 16 0xb3212130321021b332402140421042b3213032404210b198b384438140818031) = box12133_11_gram107_run0 :=
  box12133_11_gram107_run0_eq

def box12133_11_gram107 : Tree 12 := .close 16 0xb3212130321021b332402140421042b3213032404210b198b384438140818031
private theorem box12133_11_gram107_checked : box12133_11_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram105_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram107_run (by decide +kernel)

def box12133_11_gram105 : Tree 12 := .split 19 0x87b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba8442a1a871ba41a841 1 8 (152409543678286) box12133_11_gram106 box12133_11_gram107
private theorem box12133_11_gram105_checked : box12133_11_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram104_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram105_run box12133_11_gram105_left_eq box12133_11_gram105_right_eq box12133_11_gram106_checked box12133_11_gram107_checked

private def box12133_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram104_right.bind (run row12133Orientation.signs 2 0x51a442a1))).map Grid.toRows)
private def box12133_11_gram108_run0 : Option (Grid 12) := box12133_11_gram108_run0Rows.map Grid.ofRows
private theorem box12133_11_gram108_run0_eq : (box12133_11_gram104_right.bind (run row12133Orientation.signs 2 0x51a442a1)) = box12133_11_gram108_run0 := by decide +kernel

private theorem box12133_11_gram108_run : box12133_11_gram104_right.bind (run row12133Orientation.signs 2 0x51a442a1) = box12133_11_gram108_run0 :=
  box12133_11_gram108_run0_eq

private def box12133_11_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram108_run0 0 0 1 8 (152409543678286) false).map Grid.toRows)
private def box12133_11_gram108_left : Option (Grid 12) := box12133_11_gram108_leftRows.map Grid.ofRows
private theorem box12133_11_gram108_left_eq : splitChild? row12133Orientation.signs box12133_11_gram108_run0 0 0 1 8 (152409543678286) false = box12133_11_gram108_left := by decide +kernel

private def box12133_11_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram108_run0 0 0 1 8 (152409543678286) true).map Grid.toRows)
private def box12133_11_gram108_right : Option (Grid 12) := box12133_11_gram108_rightRows.map Grid.ofRows
private theorem box12133_11_gram108_right_eq : splitChild? row12133Orientation.signs box12133_11_gram108_run0 0 0 1 8 (152409543678286) true = box12133_11_gram108_right := by decide +kernel

private def box12133_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram108_left.bind (run row12133Orientation.signs 17 0x40b880b4b062b23132402140213042b360b332404210b384b184b084438140818031))).map Grid.toRows)
private def box12133_11_gram109_run0 : Option (Grid 12) := box12133_11_gram109_run0Rows.map Grid.ofRows
private theorem box12133_11_gram109_run0_eq : (box12133_11_gram108_left.bind (run row12133Orientation.signs 17 0x40b880b4b062b23132402140213042b360b332404210b384b184b084438140818031)) = box12133_11_gram109_run0 := by decide +kernel

private theorem box12133_11_gram109_run : box12133_11_gram108_left.bind (run row12133Orientation.signs 17 0x40b880b4b062b23132402140213042b360b332404210b384b184b084438140818031) = box12133_11_gram109_run0 :=
  box12133_11_gram109_run0_eq

def box12133_11_gram109 : Tree 12 := .close 17 0x40b880b4b062b23132402140213042b360b332404210b384b184b084438140818031
private theorem box12133_11_gram109_checked : box12133_11_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram108_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram109_run (by decide +kernel)

private def box12133_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram108_right.bind (run row12133Orientation.signs 32 0x21a772b6b2762175b762b7a175a1b2a172a1a271a2512140213072b6ba8551a442b3b7a1b5a1b23132402140213054b8ba8542b35183b5a1ba71b731324042105398b198ba85ba84b38493849184518343814081a8418031))).map Grid.toRows)
private def box12133_11_gram110_run0 : Option (Grid 12) := box12133_11_gram110_run0Rows.map Grid.ofRows
private theorem box12133_11_gram110_run0_eq : (box12133_11_gram108_right.bind (run row12133Orientation.signs 32 0x21a772b6b2762175b762b7a175a1b2a172a1a271a2512140213072b6ba8551a442b3b7a1b5a1b23132402140213054b8ba8542b35183b5a1ba71b731324042105398b198ba85ba84b38493849184518343814081a8418031)) = box12133_11_gram110_run0 := by decide +kernel

private def box12133_11_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram110_run0.bind (run row12133Orientation.signs 12 0x21a772b6b2762175b762b7a175a1b2a172a1a271a2512140))).map Grid.toRows)
private def box12133_11_gram110_run32 : Option (Grid 12) := box12133_11_gram110_run32Rows.map Grid.ofRows
private theorem box12133_11_gram110_run32_eq : (box12133_11_gram110_run0.bind (run row12133Orientation.signs 12 0x21a772b6b2762175b762b7a175a1b2a172a1a271a2512140)) = box12133_11_gram110_run32 := by decide +kernel

private theorem box12133_11_gram110_run : box12133_11_gram108_right.bind (run row12133Orientation.signs 44 0x21a772b6b2762175b762b7a175a1b2a172a1a271a2512140213072b6ba8551a442b3b7a1b5a1b23132402140213054b8ba8542b35183b5a1ba71b731324042105398b198ba85ba84b38493849184518343814081a8418031) = box12133_11_gram110_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0x21a772b6b2762175b762b7a175a1b2a172a1a271a2512140213072b6ba8551a442b3b7a1b5a1b23132402140213054b8ba8542b35183b5a1ba71b731324042105398b198ba85ba84b38493849184518343814081a8418031 box12133_11_gram110_run0_eq (box12133_11_gram110_run32_eq)

def box12133_11_gram110 : Tree 12 := .close 44 0x21a772b6b2762175b762b7a175a1b2a172a1a271a2512140213072b6ba8551a442b3b7a1b5a1b23132402140213054b8ba8542b35183b5a1ba71b731324042105398b198ba85ba84b38493849184518343814081a8418031
private theorem box12133_11_gram110_checked : box12133_11_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram108_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram110_run (by decide +kernel)

def box12133_11_gram108 : Tree 12 := .split 2 0x51a442a1 1 8 (152409543678286) box12133_11_gram109 box12133_11_gram110
private theorem box12133_11_gram108_checked : box12133_11_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram104_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram108_run box12133_11_gram108_left_eq box12133_11_gram108_right_eq box12133_11_gram109_checked box12133_11_gram110_checked

def box12133_11_gram104 : Tree 12 := .split 12 0x54b887b3b580b384b184b084b4985398b198938443814081 1 10 (36916291881136) box12133_11_gram105 box12133_11_gram108
private theorem box12133_11_gram104_checked : box12133_11_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram96_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram104_run box12133_11_gram104_left_eq box12133_11_gram104_right_eq box12133_11_gram105_checked box12133_11_gram108_checked

def box12133_11_gram96 : Tree 12 := .split 1 0x8031 4 8 (44501469980220) box12133_11_gram97 box12133_11_gram104
private theorem box12133_11_gram96_checked : box12133_11_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram88_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram96_run box12133_11_gram96_left_eq box12133_11_gram96_right_eq box12133_11_gram97_checked box12133_11_gram104_checked

def box12133_11_gram88 : Tree 12 := .split 0 0x0 1 8 (141247229609602) box12133_11_gram89 box12133_11_gram96
private theorem box12133_11_gram88_checked : box12133_11_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram87_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram88_run box12133_11_gram88_left_eq box12133_11_gram88_right_eq box12133_11_gram89_checked box12133_11_gram96_checked

private theorem box12133_11_gram111_run : box12133_11_gram87_right.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram87_right :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram87_right

private def box12133_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram87_right 0 0 1 8 (141247229609602) false).map Grid.toRows)
private def box12133_11_gram111_left : Option (Grid 12) := box12133_11_gram111_leftRows.map Grid.ofRows
private theorem box12133_11_gram111_left_eq : splitChild? row12133Orientation.signs box12133_11_gram87_right 0 0 1 8 (141247229609602) false = box12133_11_gram111_left := by decide +kernel

private def box12133_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram87_right 0 0 1 8 (141247229609602) true).map Grid.toRows)
private def box12133_11_gram111_right : Option (Grid 12) := box12133_11_gram111_rightRows.map Grid.ofRows
private theorem box12133_11_gram111_right_eq : splitChild? row12133Orientation.signs box12133_11_gram87_right 0 0 1 8 (141247229609602) true = box12133_11_gram111_right := by decide +kernel

private def box12133_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram111_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031))).map Grid.toRows)
private def box12133_11_gram112_run0 : Option (Grid 12) := box12133_11_gram112_run0Rows.map Grid.ofRows
private theorem box12133_11_gram112_run0_eq : (box12133_11_gram111_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031)) = box12133_11_gram112_run0 := by decide +kernel

private theorem box12133_11_gram112_run : box12133_11_gram111_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031) = box12133_11_gram112_run0 :=
  box12133_11_gram112_run0_eq

private def box12133_11_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram112_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram112_left : Option (Grid 12) := box12133_11_gram112_leftRows.map Grid.ofRows
private theorem box12133_11_gram112_left_eq : splitChild? row12133Orientation.signs box12133_11_gram112_run0 0 0 4 8 (44501469980220) false = box12133_11_gram112_left := by decide +kernel

private def box12133_11_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram112_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram112_right : Option (Grid 12) := box12133_11_gram112_rightRows.map Grid.ofRows
private theorem box12133_11_gram112_right_eq : splitChild? row12133Orientation.signs box12133_11_gram112_run0 0 0 4 8 (44501469980220) true = box12133_11_gram112_right := by decide +kernel

private def box12133_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram112_left.bind (run row12133Orientation.signs 15 0x54b8b3989381b58051b8b498b198b098938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_11_gram113_run0 : Option (Grid 12) := box12133_11_gram113_run0Rows.map Grid.ofRows
private theorem box12133_11_gram113_run0_eq : (box12133_11_gram112_left.bind (run row12133Orientation.signs 15 0x54b8b3989381b58051b8b498b198b098938491849084ba8143814081a841)) = box12133_11_gram113_run0 := by decide +kernel

private theorem box12133_11_gram113_run : box12133_11_gram112_left.bind (run row12133Orientation.signs 15 0x54b8b3989381b58051b8b498b198b098938491849084ba8143814081a841) = box12133_11_gram113_run0 :=
  box12133_11_gram113_run0_eq

private def box12133_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram113_run0 0 0 1 10 (59756934833212) false).map Grid.toRows)
private def box12133_11_gram113_left : Option (Grid 12) := box12133_11_gram113_leftRows.map Grid.ofRows
private theorem box12133_11_gram113_left_eq : splitChild? row12133Orientation.signs box12133_11_gram113_run0 0 0 1 10 (59756934833212) false = box12133_11_gram113_left := by decide +kernel

private def box12133_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram113_run0 0 0 1 10 (59756934833212) true).map Grid.toRows)
private def box12133_11_gram113_right : Option (Grid 12) := box12133_11_gram113_rightRows.map Grid.ofRows
private theorem box12133_11_gram113_right_eq : splitChild? row12133Orientation.signs box12133_11_gram113_run0 0 0 1 10 (59756934833212) true = box12133_11_gram113_right := by decide +kernel

private def box12133_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram113_left.bind (run row12133Orientation.signs 14 0xa28582403240421042a1213032404210213032404210ba8542a1a841))).map Grid.toRows)
private def box12133_11_gram114_run0 : Option (Grid 12) := box12133_11_gram114_run0Rows.map Grid.ofRows
private theorem box12133_11_gram114_run0_eq : (box12133_11_gram113_left.bind (run row12133Orientation.signs 14 0xa28582403240421042a1213032404210213032404210ba8542a1a841)) = box12133_11_gram114_run0 := by decide +kernel

private theorem box12133_11_gram114_run : box12133_11_gram113_left.bind (run row12133Orientation.signs 14 0xa28582403240421042a1213032404210213032404210ba8542a1a841) = box12133_11_gram114_run0 :=
  box12133_11_gram114_run0_eq

private def box12133_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram114_run0 0 0 1 8 (130084915540918) false).map Grid.toRows)
private def box12133_11_gram114_left : Option (Grid 12) := box12133_11_gram114_leftRows.map Grid.ofRows
private theorem box12133_11_gram114_left_eq : splitChild? row12133Orientation.signs box12133_11_gram114_run0 0 0 1 8 (130084915540918) false = box12133_11_gram114_left := by decide +kernel

private def box12133_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram114_run0 0 0 1 8 (130084915540918) true).map Grid.toRows)
private def box12133_11_gram114_right : Option (Grid 12) := box12133_11_gram114_rightRows.map Grid.ofRows
private theorem box12133_11_gram114_right_eq : splitChild? row12133Orientation.signs box12133_11_gram114_run0 0 0 1 8 (130084915540918) true = box12133_11_gram114_right := by decide +kernel

private def box12133_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram114_left.bind (run row12133Orientation.signs 15 0xb3212130321021baba85a285ba71b731b23182403240b1984081a8418031))).map Grid.toRows)
private def box12133_11_gram115_run0 : Option (Grid 12) := box12133_11_gram115_run0Rows.map Grid.ofRows
private theorem box12133_11_gram115_run0_eq : (box12133_11_gram114_left.bind (run row12133Orientation.signs 15 0xb3212130321021baba85a285ba71b731b23182403240b1984081a8418031)) = box12133_11_gram115_run0 := by decide +kernel

private theorem box12133_11_gram115_run : box12133_11_gram114_left.bind (run row12133Orientation.signs 15 0xb3212130321021baba85a285ba71b731b23182403240b1984081a8418031) = box12133_11_gram115_run0 :=
  box12133_11_gram115_run0_eq

def box12133_11_gram115 : Tree 12 := .close 15 0xb3212130321021baba85a285ba71b731b23182403240b1984081a8418031
private theorem box12133_11_gram115_checked : box12133_11_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram114_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram115_run (by decide +kernel)

private def box12133_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram114_right.bind (run row12133Orientation.signs 25 0x21b0b1802130b210321021b3b0626032b23132404210b398b198b09842b3b2a1ba81b4819381438190814081a84180312130))).map Grid.toRows)
private def box12133_11_gram116_run0 : Option (Grid 12) := box12133_11_gram116_run0Rows.map Grid.ofRows
private theorem box12133_11_gram116_run0_eq : (box12133_11_gram114_right.bind (run row12133Orientation.signs 25 0x21b0b1802130b210321021b3b0626032b23132404210b398b198b09842b3b2a1ba81b4819381438190814081a84180312130)) = box12133_11_gram116_run0 := by decide +kernel

private theorem box12133_11_gram116_run : box12133_11_gram114_right.bind (run row12133Orientation.signs 25 0x21b0b1802130b210321021b3b0626032b23132404210b398b198b09842b3b2a1ba81b4819381438190814081a84180312130) = box12133_11_gram116_run0 :=
  box12133_11_gram116_run0_eq

def box12133_11_gram116 : Tree 12 := .close 25 0x21b0b1802130b210321021b3b0626032b23132404210b398b198b09842b3b2a1ba81b4819381438190814081a84180312130
private theorem box12133_11_gram116_checked : box12133_11_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram114_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram116_run (by decide +kernel)

def box12133_11_gram114 : Tree 12 := .split 14 0xa28582403240421042a1213032404210213032404210ba8542a1a841 1 8 (130084915540918) box12133_11_gram115 box12133_11_gram116
private theorem box12133_11_gram114_checked : box12133_11_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram113_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram114_run box12133_11_gram114_left_eq box12133_11_gram114_right_eq box12133_11_gram115_checked box12133_11_gram116_checked

private def box12133_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram113_right.bind (run row12133Orientation.signs 9 0x3240421051a9ba8551a442a1a941a841a041))).map Grid.toRows)
private def box12133_11_gram117_run0 : Option (Grid 12) := box12133_11_gram117_run0Rows.map Grid.ofRows
private theorem box12133_11_gram117_run0_eq : (box12133_11_gram113_right.bind (run row12133Orientation.signs 9 0x3240421051a9ba8551a442a1a941a841a041)) = box12133_11_gram117_run0 := by decide +kernel

private theorem box12133_11_gram117_run : box12133_11_gram113_right.bind (run row12133Orientation.signs 9 0x3240421051a9ba8551a442a1a941a841a041) = box12133_11_gram117_run0 :=
  box12133_11_gram117_run0_eq

private def box12133_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram117_run0 0 0 1 8 (130084915540918) false).map Grid.toRows)
private def box12133_11_gram117_left : Option (Grid 12) := box12133_11_gram117_leftRows.map Grid.ofRows
private theorem box12133_11_gram117_left_eq : splitChild? row12133Orientation.signs box12133_11_gram117_run0 0 0 1 8 (130084915540918) false = box12133_11_gram117_left := by decide +kernel

private def box12133_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram117_run0 0 0 1 8 (130084915540918) true).map Grid.toRows)
private def box12133_11_gram117_right : Option (Grid 12) := box12133_11_gram117_rightRows.map Grid.ofRows
private theorem box12133_11_gram117_right_eq : splitChild? row12133Orientation.signs box12133_11_gram117_run0 0 0 1 8 (130084915540918) true = box12133_11_gram117_right := by decide +kernel

private def box12133_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram117_left.bind (run row12133Orientation.signs 20 0xba71b731ba21b3212130321021baba85a285b5a1ba818240421051b8b19842a14081a84180312130))).map Grid.toRows)
private def box12133_11_gram118_run0 : Option (Grid 12) := box12133_11_gram118_run0Rows.map Grid.ofRows
private theorem box12133_11_gram118_run0_eq : (box12133_11_gram117_left.bind (run row12133Orientation.signs 20 0xba71b731ba21b3212130321021baba85a285b5a1ba818240421051b8b19842a14081a84180312130)) = box12133_11_gram118_run0 := by decide +kernel

private theorem box12133_11_gram118_run : box12133_11_gram117_left.bind (run row12133Orientation.signs 20 0xba71b731ba21b3212130321021baba85a285b5a1ba818240421051b8b19842a14081a84180312130) = box12133_11_gram118_run0 :=
  box12133_11_gram118_run0_eq

def box12133_11_gram118 : Tree 12 := .close 20 0xba71b731ba21b3212130321021baba85a285b5a1ba818240421051b8b19842a14081a84180312130
private theorem box12133_11_gram118_checked : box12133_11_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram117_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram118_run (by decide +kernel)

private def box12133_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram117_right.bind (run row12133Orientation.signs 32 0xb052b5a1b2a1a2512130321021ba51a950a9a095ba8550b2b052b5a1b2a150a1ba81a251a941a041a89051a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130))).map Grid.toRows)
private def box12133_11_gram119_run0 : Option (Grid 12) := box12133_11_gram119_run0Rows.map Grid.ofRows
private theorem box12133_11_gram119_run0_eq : (box12133_11_gram117_right.bind (run row12133Orientation.signs 32 0xb052b5a1b2a1a2512130321021ba51a950a9a095ba8550b2b052b5a1b2a150a1ba81a251a941a041a89051a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130)) = box12133_11_gram119_run0 := by decide +kernel

private def box12133_11_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram119_run0.bind (run row12133Orientation.signs 5 0xb052b5a1b2a1a2512130))).map Grid.toRows)
private def box12133_11_gram119_run32 : Option (Grid 12) := box12133_11_gram119_run32Rows.map Grid.ofRows
private theorem box12133_11_gram119_run32_eq : (box12133_11_gram119_run0.bind (run row12133Orientation.signs 5 0xb052b5a1b2a1a2512130)) = box12133_11_gram119_run32 := by decide +kernel

private theorem box12133_11_gram119_run : box12133_11_gram117_right.bind (run row12133Orientation.signs 37 0xb052b5a1b2a1a2512130321021ba51a950a9a095ba8550b2b052b5a1b2a150a1ba81a251a941a041a89051a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130) = box12133_11_gram119_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xb052b5a1b2a1a2512130321021ba51a950a9a095ba8550b2b052b5a1b2a150a1ba81a251a941a041a89051a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130 box12133_11_gram119_run0_eq (box12133_11_gram119_run32_eq)

def box12133_11_gram119 : Tree 12 := .close 37 0xb052b5a1b2a1a2512130321021ba51a950a9a095ba8550b2b052b5a1b2a150a1ba81a251a941a041a89051a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130
private theorem box12133_11_gram119_checked : box12133_11_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram117_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram119_run (by decide +kernel)

def box12133_11_gram117 : Tree 12 := .split 9 0x3240421051a9ba8551a442a1a941a841a041 1 8 (130084915540918) box12133_11_gram118 box12133_11_gram119
private theorem box12133_11_gram117_checked : box12133_11_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram113_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram117_run box12133_11_gram117_left_eq box12133_11_gram117_right_eq box12133_11_gram118_checked box12133_11_gram119_checked

def box12133_11_gram113 : Tree 12 := .split 15 0x54b8b3989381b58051b8b498b198b098938491849084ba8143814081a841 1 10 (59756934833212) box12133_11_gram114 box12133_11_gram117
private theorem box12133_11_gram113_checked : box12133_11_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram112_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram113_run box12133_11_gram113_left_eq box12133_11_gram113_right_eq box12133_11_gram114_checked box12133_11_gram117_checked

private def box12133_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram112_right.bind (run row12133Orientation.signs 32 0x402142b021b0b2402140b1302130321040b821a442b3b062b2a1a2513240213042a551a43240421054b842a5ba8560b3ba71b731b580213054b8ba84b384b184b0845183b58032404210b4985398b0989384908442a143814081a841))).map Grid.toRows)
private def box12133_11_gram120_run0 : Option (Grid 12) := box12133_11_gram120_run0Rows.map Grid.ofRows
private theorem box12133_11_gram120_run0_eq : (box12133_11_gram112_right.bind (run row12133Orientation.signs 32 0x402142b021b0b2402140b1302130321040b821a442b3b062b2a1a2513240213042a551a43240421054b842a5ba8560b3ba71b731b580213054b8ba84b384b184b0845183b58032404210b4985398b0989384908442a143814081a841)) = box12133_11_gram120_run0 := by decide +kernel

private def box12133_11_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram120_run0.bind (run row12133Orientation.signs 14 0x402142b021b0b2402140b1302130321040b821a442b3b062b2a1a251))).map Grid.toRows)
private def box12133_11_gram120_run32 : Option (Grid 12) := box12133_11_gram120_run32Rows.map Grid.ofRows
private theorem box12133_11_gram120_run32_eq : (box12133_11_gram120_run0.bind (run row12133Orientation.signs 14 0x402142b021b0b2402140b1302130321040b821a442b3b062b2a1a251)) = box12133_11_gram120_run32 := by decide +kernel

private theorem box12133_11_gram120_run : box12133_11_gram112_right.bind (run row12133Orientation.signs 46 0x402142b021b0b2402140b1302130321040b821a442b3b062b2a1a2513240213042a551a43240421054b842a5ba8560b3ba71b731b580213054b8ba84b384b184b0845183b58032404210b4985398b0989384908442a143814081a841) = box12133_11_gram120_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0x402142b021b0b2402140b1302130321040b821a442b3b062b2a1a2513240213042a551a43240421054b842a5ba8560b3ba71b731b580213054b8ba84b384b184b0845183b58032404210b4985398b0989384908442a143814081a841 box12133_11_gram120_run0_eq (box12133_11_gram120_run32_eq)

def box12133_11_gram120 : Tree 12 := .close 46 0x402142b021b0b2402140b1302130321040b821a442b3b062b2a1a2513240213042a551a43240421054b842a5ba8560b3ba71b731b580213054b8ba84b384b184b0845183b58032404210b4985398b0989384908442a143814081a841
private theorem box12133_11_gram120_checked : box12133_11_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram112_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram120_run (by decide +kernel)

def box12133_11_gram112 : Tree 12 := .split 7 0x90819031b1989384938143818031 4 8 (44501469980220) box12133_11_gram113 box12133_11_gram120
private theorem box12133_11_gram112_checked : box12133_11_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram111_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram112_run box12133_11_gram112_left_eq box12133_11_gram112_right_eq box12133_11_gram113_checked box12133_11_gram120_checked

private def box12133_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram111_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_11_gram121_run0 : Option (Grid 12) := box12133_11_gram121_run0Rows.map Grid.ofRows
private theorem box12133_11_gram121_run0_eq : (box12133_11_gram111_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_11_gram121_run0 := by decide +kernel

private theorem box12133_11_gram121_run : box12133_11_gram111_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_11_gram121_run0 :=
  box12133_11_gram121_run0_eq

private def box12133_11_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram121_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram121_left : Option (Grid 12) := box12133_11_gram121_leftRows.map Grid.ofRows
private theorem box12133_11_gram121_left_eq : splitChild? row12133Orientation.signs box12133_11_gram121_run0 0 0 4 8 (44501469980220) false = box12133_11_gram121_left := by decide +kernel

private def box12133_11_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram121_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram121_right : Option (Grid 12) := box12133_11_gram121_rightRows.map Grid.ofRows
private theorem box12133_11_gram121_right_eq : splitChild? row12133Orientation.signs box12133_11_gram121_run0 0 0 4 8 (44501469980220) true = box12133_11_gram121_right := by decide +kernel

private def box12133_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram121_left.bind (run row12133Orientation.signs 15 0x51a454b8b580b098509851839031b3985398b4819381b198938491844381))).map Grid.toRows)
private def box12133_11_gram122_run0 : Option (Grid 12) := box12133_11_gram122_run0Rows.map Grid.ofRows
private theorem box12133_11_gram122_run0_eq : (box12133_11_gram121_left.bind (run row12133Orientation.signs 15 0x51a454b8b580b098509851839031b3985398b4819381b198938491844381)) = box12133_11_gram122_run0 := by decide +kernel

private theorem box12133_11_gram122_run : box12133_11_gram121_left.bind (run row12133Orientation.signs 15 0x51a454b8b580b098509851839031b3985398b4819381b198938491844381) = box12133_11_gram122_run0 :=
  box12133_11_gram122_run0_eq

private def box12133_11_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram122_run0 0 0 1 10 (59756934833212) false).map Grid.toRows)
private def box12133_11_gram122_left : Option (Grid 12) := box12133_11_gram122_leftRows.map Grid.ofRows
private theorem box12133_11_gram122_left_eq : splitChild? row12133Orientation.signs box12133_11_gram122_run0 0 0 1 10 (59756934833212) false = box12133_11_gram122_left := by decide +kernel

private def box12133_11_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram122_run0 0 0 1 10 (59756934833212) true).map Grid.toRows)
private def box12133_11_gram122_right : Option (Grid 12) := box12133_11_gram122_rightRows.map Grid.ofRows
private theorem box12133_11_gram122_right_eq : splitChild? row12133Orientation.signs box12133_11_gram122_run0 0 0 1 10 (59756934833212) true = box12133_11_gram122_right := by decide +kernel

private def box12133_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram122_left.bind (run row12133Orientation.signs 2 0x51a9a941))).map Grid.toRows)
private def box12133_11_gram123_run0 : Option (Grid 12) := box12133_11_gram123_run0Rows.map Grid.ofRows
private theorem box12133_11_gram123_run0_eq : (box12133_11_gram122_left.bind (run row12133Orientation.signs 2 0x51a9a941)) = box12133_11_gram123_run0 := by decide +kernel

private theorem box12133_11_gram123_run : box12133_11_gram122_left.bind (run row12133Orientation.signs 2 0x51a9a941) = box12133_11_gram123_run0 :=
  box12133_11_gram123_run0_eq

private def box12133_11_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram123_run0 0 0 1 8 (152409543678286) false).map Grid.toRows)
private def box12133_11_gram123_left : Option (Grid 12) := box12133_11_gram123_leftRows.map Grid.ofRows
private theorem box12133_11_gram123_left_eq : splitChild? row12133Orientation.signs box12133_11_gram123_run0 0 0 1 8 (152409543678286) false = box12133_11_gram123_left := by decide +kernel

private def box12133_11_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram123_run0 0 0 1 8 (152409543678286) true).map Grid.toRows)
private def box12133_11_gram123_right : Option (Grid 12) := box12133_11_gram123_rightRows.map Grid.ofRows
private theorem box12133_11_gram123_right_eq : splitChild? row12133Orientation.signs box12133_11_gram123_run0 0 0 1 8 (152409543678286) true = box12133_11_gram123_right := by decide +kernel

private def box12133_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram123_left.bind (run row12133Orientation.signs 23 0xb0a2a052a2b1b2a1a2512130321021ba50a9ba85b5a1ba81ba51a251a04151b8b198b098ba8590814081a8418031))).map Grid.toRows)
private def box12133_11_gram124_run0 : Option (Grid 12) := box12133_11_gram124_run0Rows.map Grid.ofRows
private theorem box12133_11_gram124_run0_eq : (box12133_11_gram123_left.bind (run row12133Orientation.signs 23 0xb0a2a052a2b1b2a1a2512130321021ba50a9ba85b5a1ba81ba51a251a04151b8b198b098ba8590814081a8418031)) = box12133_11_gram124_run0 := by decide +kernel

private theorem box12133_11_gram124_run : box12133_11_gram123_left.bind (run row12133Orientation.signs 23 0xb0a2a052a2b1b2a1a2512130321021ba50a9ba85b5a1ba81ba51a251a04151b8b198b098ba8590814081a8418031) = box12133_11_gram124_run0 :=
  box12133_11_gram124_run0_eq

def box12133_11_gram124 : Tree 12 := .close 23 0xb0a2a052a2b1b2a1a2512130321021ba50a9ba85b5a1ba81ba51a251a04151b8b198b098ba8590814081a8418031
private theorem box12133_11_gram124_checked : box12133_11_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram123_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram124_run (by decide +kernel)

private def box12133_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram123_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81ba51a251a04151b8b198b0985098ba854081a8418031))).map Grid.toRows)
private def box12133_11_gram125_run0 : Option (Grid 12) := box12133_11_gram125_run0Rows.map Grid.ofRows
private theorem box12133_11_gram125_run0_eq : (box12133_11_gram123_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81ba51a251a04151b8b198b0985098ba854081a8418031)) = box12133_11_gram125_run0 := by decide +kernel

private theorem box12133_11_gram125_run : box12133_11_gram123_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81ba51a251a04151b8b198b0985098ba854081a8418031) = box12133_11_gram125_run0 :=
  box12133_11_gram125_run0_eq

def box12133_11_gram125 : Tree 12 := .close 16 0xb052b5a1b2a150a1ba81ba51a251a04151b8b198b0985098ba854081a8418031
private theorem box12133_11_gram125_checked : box12133_11_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram123_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram125_run (by decide +kernel)

def box12133_11_gram123 : Tree 12 := .split 2 0x51a9a941 1 8 (152409543678286) box12133_11_gram124 box12133_11_gram125
private theorem box12133_11_gram123_checked : box12133_11_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram122_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram123_run box12133_11_gram123_left_eq box12133_11_gram123_right_eq box12133_11_gram124_checked box12133_11_gram125_checked

private def box12133_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram122_right.bind (run row12133Orientation.signs 6 0xba85a251a05151a9a941a841))).map Grid.toRows)
private def box12133_11_gram126_run0 : Option (Grid 12) := box12133_11_gram126_run0Rows.map Grid.ofRows
private theorem box12133_11_gram126_run0_eq : (box12133_11_gram122_right.bind (run row12133Orientation.signs 6 0xba85a251a05151a9a941a841)) = box12133_11_gram126_run0 := by decide +kernel

private theorem box12133_11_gram126_run : box12133_11_gram122_right.bind (run row12133Orientation.signs 6 0xba85a251a05151a9a941a841) = box12133_11_gram126_run0 :=
  box12133_11_gram126_run0_eq

private def box12133_11_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram126_run0 0 0 1 8 (152409543678286) false).map Grid.toRows)
private def box12133_11_gram126_left : Option (Grid 12) := box12133_11_gram126_leftRows.map Grid.ofRows
private theorem box12133_11_gram126_left_eq : splitChild? row12133Orientation.signs box12133_11_gram126_run0 0 0 1 8 (152409543678286) false = box12133_11_gram126_left := by decide +kernel

private def box12133_11_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram126_run0 0 0 1 8 (152409543678286) true).map Grid.toRows)
private def box12133_11_gram126_right : Option (Grid 12) := box12133_11_gram126_rightRows.map Grid.ofRows
private theorem box12133_11_gram126_right_eq : splitChild? row12133Orientation.signs box12133_11_gram126_run0 0 0 1 8 (152409543678286) true = box12133_11_gram126_right := by decide +kernel

private def box12133_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram126_left.bind (run row12133Orientation.signs 13 0xa2b1ba81ba51a2512130321021ba51b8b198ba85ba81b581a841))).map Grid.toRows)
private def box12133_11_gram127_run0 : Option (Grid 12) := box12133_11_gram127_run0Rows.map Grid.ofRows
private theorem box12133_11_gram127_run0_eq : (box12133_11_gram126_left.bind (run row12133Orientation.signs 13 0xa2b1ba81ba51a2512130321021ba51b8b198ba85ba81b581a841)) = box12133_11_gram127_run0 := by decide +kernel

private theorem box12133_11_gram127_run : box12133_11_gram126_left.bind (run row12133Orientation.signs 13 0xa2b1ba81ba51a2512130321021ba51b8b198ba85ba81b581a841) = box12133_11_gram127_run0 :=
  box12133_11_gram127_run0_eq

def box12133_11_gram127 : Tree 12 := .close 13 0xa2b1ba81ba51a2512130321021ba51b8b198ba85ba81b581a841
private theorem box12133_11_gram127_checked : box12133_11_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram126_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram127_run (by decide +kernel)

private def box12133_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram126_right.bind (run row12133Orientation.signs 12 0xb09890b3b052b2a150a1ba81b5819381a0819081a8418031))).map Grid.toRows)
private def box12133_11_gram128_run0 : Option (Grid 12) := box12133_11_gram128_run0Rows.map Grid.ofRows
private theorem box12133_11_gram128_run0_eq : (box12133_11_gram126_right.bind (run row12133Orientation.signs 12 0xb09890b3b052b2a150a1ba81b5819381a0819081a8418031)) = box12133_11_gram128_run0 := by decide +kernel

private theorem box12133_11_gram128_run : box12133_11_gram126_right.bind (run row12133Orientation.signs 12 0xb09890b3b052b2a150a1ba81b5819381a0819081a8418031) = box12133_11_gram128_run0 :=
  box12133_11_gram128_run0_eq

def box12133_11_gram128 : Tree 12 := .close 12 0xb09890b3b052b2a150a1ba81b5819381a0819081a8418031
private theorem box12133_11_gram128_checked : box12133_11_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram126_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram128_run (by decide +kernel)

def box12133_11_gram126 : Tree 12 := .split 6 0xba85a251a05151a9a941a841 1 8 (152409543678286) box12133_11_gram127 box12133_11_gram128
private theorem box12133_11_gram126_checked : box12133_11_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram122_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram126_run box12133_11_gram126_left_eq box12133_11_gram126_right_eq box12133_11_gram127_checked box12133_11_gram128_checked

def box12133_11_gram122 : Tree 12 := .split 15 0x51a454b8b580b098509851839031b3985398b4819381b198938491844381 1 10 (59756934833212) box12133_11_gram123 box12133_11_gram126
private theorem box12133_11_gram122_checked : box12133_11_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram121_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram122_run box12133_11_gram122_left_eq box12133_11_gram122_right_eq box12133_11_gram123_checked box12133_11_gram126_checked

private def box12133_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram121_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841))).map Grid.toRows)
private def box12133_11_gram129_run0 : Option (Grid 12) := box12133_11_gram129_run0Rows.map Grid.ofRows
private theorem box12133_11_gram129_run0_eq : (box12133_11_gram121_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841)) = box12133_11_gram129_run0 := by decide +kernel

private theorem box12133_11_gram129_run : box12133_11_gram121_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841) = box12133_11_gram129_run0 :=
  box12133_11_gram129_run0_eq

private def box12133_11_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram129_run0 0 0 1 10 (59756934833212) false).map Grid.toRows)
private def box12133_11_gram129_left : Option (Grid 12) := box12133_11_gram129_leftRows.map Grid.ofRows
private theorem box12133_11_gram129_left_eq : splitChild? row12133Orientation.signs box12133_11_gram129_run0 0 0 1 10 (59756934833212) false = box12133_11_gram129_left := by decide +kernel

private def box12133_11_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram129_run0 0 0 1 10 (59756934833212) true).map Grid.toRows)
private def box12133_11_gram129_right : Option (Grid 12) := box12133_11_gram129_rightRows.map Grid.ofRows
private theorem box12133_11_gram129_right_eq : splitChild? row12133Orientation.signs box12133_11_gram129_run0 0 0 1 10 (59756934833212) true = box12133_11_gram129_right := by decide +kernel

private def box12133_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram129_left.bind (run row12133Orientation.signs 19 0x312021a442b3a25142512130321021baa251ba8551a4b5a154b8ba85b5a1ba41ba85ba84a841))).map Grid.toRows)
private def box12133_11_gram130_run0 : Option (Grid 12) := box12133_11_gram130_run0Rows.map Grid.ofRows
private theorem box12133_11_gram130_run0_eq : (box12133_11_gram129_left.bind (run row12133Orientation.signs 19 0x312021a442b3a25142512130321021baa251ba8551a4b5a154b8ba85b5a1ba41ba85ba84a841)) = box12133_11_gram130_run0 := by decide +kernel

private theorem box12133_11_gram130_run : box12133_11_gram129_left.bind (run row12133Orientation.signs 19 0x312021a442b3a25142512130321021baa251ba8551a4b5a154b8ba85b5a1ba41ba85ba84a841) = box12133_11_gram130_run0 :=
  box12133_11_gram130_run0_eq

def box12133_11_gram130 : Tree 12 := .close 19 0x312021a442b3a25142512130321021baa251ba8551a4b5a154b8ba85b5a1ba41ba85ba84a841
private theorem box12133_11_gram130_checked : box12133_11_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram129_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram130_run (by decide +kernel)

private def box12133_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram129_right.bind (run row12133Orientation.signs 16 0xa2b1a2512130321021bab19881a5ba85918551a4a25154b851a4b5a1ba41a841))).map Grid.toRows)
private def box12133_11_gram131_run0 : Option (Grid 12) := box12133_11_gram131_run0Rows.map Grid.ofRows
private theorem box12133_11_gram131_run0_eq : (box12133_11_gram129_right.bind (run row12133Orientation.signs 16 0xa2b1a2512130321021bab19881a5ba85918551a4a25154b851a4b5a1ba41a841)) = box12133_11_gram131_run0 := by decide +kernel

private theorem box12133_11_gram131_run : box12133_11_gram129_right.bind (run row12133Orientation.signs 16 0xa2b1a2512130321021bab19881a5ba85918551a4a25154b851a4b5a1ba41a841) = box12133_11_gram131_run0 :=
  box12133_11_gram131_run0_eq

def box12133_11_gram131 : Tree 12 := .close 16 0xa2b1a2512130321021bab19881a5ba85918551a4a25154b851a4b5a1ba41a841
private theorem box12133_11_gram131_checked : box12133_11_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram129_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram131_run (by decide +kernel)

def box12133_11_gram129 : Tree 12 := .split 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841 1 10 (59756934833212) box12133_11_gram130 box12133_11_gram131
private theorem box12133_11_gram129_checked : box12133_11_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram121_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram129_run box12133_11_gram129_left_eq box12133_11_gram129_right_eq box12133_11_gram130_checked box12133_11_gram131_checked

def box12133_11_gram121 : Tree 12 := .split 1 0x8031 4 8 (44501469980220) box12133_11_gram122 box12133_11_gram129
private theorem box12133_11_gram121_checked : box12133_11_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram111_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram121_run box12133_11_gram121_left_eq box12133_11_gram121_right_eq box12133_11_gram122_checked box12133_11_gram129_checked

def box12133_11_gram111 : Tree 12 := .split 0 0x0 1 8 (141247229609602) box12133_11_gram112 box12133_11_gram121
private theorem box12133_11_gram111_checked : box12133_11_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram87_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram111_run box12133_11_gram111_left_eq box12133_11_gram111_right_eq box12133_11_gram112_checked box12133_11_gram121_checked

def box12133_11_gram87 : Tree 12 := .split 1 0x9184 1 10 (48336613357174) box12133_11_gram88 box12133_11_gram111
theorem box12133_11_gram87_checked : box12133_11_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram86_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram87_run box12133_11_gram87_left_eq box12133_11_gram87_right_eq box12133_11_gram88_checked box12133_11_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
