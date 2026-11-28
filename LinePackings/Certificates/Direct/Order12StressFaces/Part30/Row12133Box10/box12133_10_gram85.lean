module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

/-! # Gram checks for row 12133 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram84_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_10_gram85_run0 : Option (Grid 12) := box12133_10_gram85_run0Rows.map Grid.ofRows
private theorem box12133_10_gram85_run0_eq : (box12133_10_gram84_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_10_gram85_run0 := by decide +kernel

private theorem box12133_10_gram85_run : box12133_10_gram84_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_10_gram85_run0 :=
  box12133_10_gram85_run0_eq

private def box12133_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram85_run0 0 0 1 10 (47336463770565) false).map Grid.toRows)
private def box12133_10_gram85_left : Option (Grid 12) := box12133_10_gram85_leftRows.map Grid.ofRows
private theorem box12133_10_gram85_left_eq : splitChild? row12133Orientation.signs box12133_10_gram85_run0 0 0 1 10 (47336463770565) false = box12133_10_gram85_left := by decide +kernel

private def box12133_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram85_run0 0 0 1 10 (47336463770565) true).map Grid.toRows)
private def box12133_10_gram85_right : Option (Grid 12) := box12133_10_gram85_rightRows.map Grid.ofRows
private theorem box12133_10_gram85_right_eq : splitChild? row12133Orientation.signs box12133_10_gram85_run0 0 0 1 10 (47336463770565) true = box12133_10_gram85_right := by decide +kernel

private theorem box12133_10_gram86_run : box12133_10_gram85_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram85_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram85_left

private def box12133_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram85_left 0 0 1 8 (140631616471862) false).map Grid.toRows)
private def box12133_10_gram86_left : Option (Grid 12) := box12133_10_gram86_leftRows.map Grid.ofRows
private theorem box12133_10_gram86_left_eq : splitChild? row12133Orientation.signs box12133_10_gram85_left 0 0 1 8 (140631616471862) false = box12133_10_gram86_left := by decide +kernel

private def box12133_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram85_left 0 0 1 8 (140631616471862) true).map Grid.toRows)
private def box12133_10_gram86_right : Option (Grid 12) := box12133_10_gram86_rightRows.map Grid.ofRows
private theorem box12133_10_gram86_right_eq : splitChild? row12133Orientation.signs box12133_10_gram85_left 0 0 1 8 (140631616471862) true = box12133_10_gram86_right := by decide +kernel

private def box12133_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram86_left.bind (run row12133Orientation.signs 19 0x3240421021303240421021303240421021303240421042a19081903193849381438140818031))).map Grid.toRows)
private def box12133_10_gram87_run0 : Option (Grid 12) := box12133_10_gram87_run0Rows.map Grid.ofRows
private theorem box12133_10_gram87_run0_eq : (box12133_10_gram86_left.bind (run row12133Orientation.signs 19 0x3240421021303240421021303240421021303240421042a19081903193849381438140818031)) = box12133_10_gram87_run0 := by decide +kernel

private theorem box12133_10_gram87_run : box12133_10_gram86_left.bind (run row12133Orientation.signs 19 0x3240421021303240421021303240421021303240421042a19081903193849381438140818031) = box12133_10_gram87_run0 :=
  box12133_10_gram87_run0_eq

private def box12133_10_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram87_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram87_left : Option (Grid 12) := box12133_10_gram87_leftRows.map Grid.ofRows
private theorem box12133_10_gram87_left_eq : splitChild? row12133Orientation.signs box12133_10_gram87_run0 0 0 4 8 (43485513874193) false = box12133_10_gram87_left := by decide +kernel

private def box12133_10_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram87_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram87_right : Option (Grid 12) := box12133_10_gram87_rightRows.map Grid.ofRows
private theorem box12133_10_gram87_right_eq : splitChild? row12133Orientation.signs box12133_10_gram87_run0 0 0 4 8 (43485513874193) true = box12133_10_gram87_right := by decide +kernel

private def box12133_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram87_left.bind (run row12133Orientation.signs 28 0x324042102130324042102130324042102130324042102130324042102130b3989381b731b5803240b498b198b09893849184908443814081))).map Grid.toRows)
private def box12133_10_gram88_run0 : Option (Grid 12) := box12133_10_gram88_run0Rows.map Grid.ofRows
private theorem box12133_10_gram88_run0_eq : (box12133_10_gram87_left.bind (run row12133Orientation.signs 28 0x324042102130324042102130324042102130324042102130324042102130b3989381b731b5803240b498b198b09893849184908443814081)) = box12133_10_gram88_run0 := by decide +kernel

private theorem box12133_10_gram88_run : box12133_10_gram87_left.bind (run row12133Orientation.signs 28 0x324042102130324042102130324042102130324042102130324042102130b3989381b731b5803240b498b198b09893849184908443814081) = box12133_10_gram88_run0 :=
  box12133_10_gram88_run0_eq

private def box12133_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram88_run0 0 0 1 10 (35871091317407) false).map Grid.toRows)
private def box12133_10_gram88_left : Option (Grid 12) := box12133_10_gram88_leftRows.map Grid.ofRows
private theorem box12133_10_gram88_left_eq : splitChild? row12133Orientation.signs box12133_10_gram88_run0 0 0 1 10 (35871091317407) false = box12133_10_gram88_left := by decide +kernel

private def box12133_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram88_run0 0 0 1 10 (35871091317407) true).map Grid.toRows)
private def box12133_10_gram88_right : Option (Grid 12) := box12133_10_gram88_rightRows.map Grid.ofRows
private theorem box12133_10_gram88_right_eq : splitChild? row12133Orientation.signs box12133_10_gram88_run0 0 0 1 10 (35871091317407) true = box12133_10_gram88_right := by decide +kernel

private def box12133_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram88_left.bind (run row12133Orientation.signs 32 0xb062b2a1a27172b6a2856072b7a1b2a170a1ba71a87172b6a28587b370b3a073b7a1ba81a871b2718240421072b687b370b3a3b1b7a1ba81ba41a841a341a041b2312130))).map Grid.toRows)
private def box12133_10_gram89_run0 : Option (Grid 12) := box12133_10_gram89_run0Rows.map Grid.ofRows
private theorem box12133_10_gram89_run0_eq : (box12133_10_gram88_left.bind (run row12133Orientation.signs 32 0xb062b2a1a27172b6a2856072b7a1b2a170a1ba71a87172b6a28587b370b3a073b7a1ba81a871b2718240421072b687b370b3a3b1b7a1ba81ba41a841a341a041b2312130)) = box12133_10_gram89_run0 := by decide +kernel

private def box12133_10_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram89_run0.bind (run row12133Orientation.signs 2 0xb062b2a1))).map Grid.toRows)
private def box12133_10_gram89_run32 : Option (Grid 12) := box12133_10_gram89_run32Rows.map Grid.ofRows
private theorem box12133_10_gram89_run32_eq : (box12133_10_gram89_run0.bind (run row12133Orientation.signs 2 0xb062b2a1)) = box12133_10_gram89_run32 := by decide +kernel

private theorem box12133_10_gram89_run : box12133_10_gram88_left.bind (run row12133Orientation.signs 34 0xb062b2a1a27172b6a2856072b7a1b2a170a1ba71a87172b6a28587b370b3a073b7a1ba81a871b2718240421072b687b370b3a3b1b7a1ba81ba41a841a341a041b2312130) = box12133_10_gram89_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb062b2a1a27172b6a2856072b7a1b2a170a1ba71a87172b6a28587b370b3a073b7a1ba81a871b2718240421072b687b370b3a3b1b7a1ba81ba41a841a341a041b2312130 box12133_10_gram89_run0_eq (box12133_10_gram89_run32_eq)

def box12133_10_gram89 : Tree 12 := .close 34 0xb062b2a1a27172b6a2856072b7a1b2a170a1ba71a87172b6a28587b370b3a073b7a1ba81a871b2718240421072b687b370b3a3b1b7a1ba81ba41a841a341a041b2312130
private theorem box12133_10_gram89_checked : box12133_10_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram89_run (by decide +kernel)

private def box12133_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram88_right.bind (run row12133Orientation.signs 3 0x8240ba81a841))).map Grid.toRows)
private def box12133_10_gram90_run0 : Option (Grid 12) := box12133_10_gram90_run0Rows.map Grid.ofRows
private theorem box12133_10_gram90_run0_eq : (box12133_10_gram88_right.bind (run row12133Orientation.signs 3 0x8240ba81a841)) = box12133_10_gram90_run0 := by decide +kernel

private theorem box12133_10_gram90_run : box12133_10_gram88_right.bind (run row12133Orientation.signs 3 0x8240ba81a841) = box12133_10_gram90_run0 :=
  box12133_10_gram90_run0_eq

private def box12133_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram90_run0 0 0 1 8 (129428272864710) false).map Grid.toRows)
private def box12133_10_gram90_left : Option (Grid 12) := box12133_10_gram90_leftRows.map Grid.ofRows
private theorem box12133_10_gram90_left_eq : splitChild? row12133Orientation.signs box12133_10_gram90_run0 0 0 1 8 (129428272864710) false = box12133_10_gram90_left := by decide +kernel

private def box12133_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram90_run0 0 0 1 8 (129428272864710) true).map Grid.toRows)
private def box12133_10_gram90_right : Option (Grid 12) := box12133_10_gram90_rightRows.map Grid.ofRows
private theorem box12133_10_gram90_right_eq : splitChild? row12133Orientation.signs box12133_10_gram90_run0 0 0 1 8 (129428272864710) true = box12133_10_gram90_right := by decide +kernel

private def box12133_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram90_left.bind (run row12133Orientation.signs 19 0xb13232b1b231b321324021304210321021bab398b198ba85a285938442b343814081ba71a841))).map Grid.toRows)
private def box12133_10_gram91_run0 : Option (Grid 12) := box12133_10_gram91_run0Rows.map Grid.ofRows
private theorem box12133_10_gram91_run0_eq : (box12133_10_gram90_left.bind (run row12133Orientation.signs 19 0xb13232b1b231b321324021304210321021bab398b198ba85a285938442b343814081ba71a841)) = box12133_10_gram91_run0 := by decide +kernel

private theorem box12133_10_gram91_run : box12133_10_gram90_left.bind (run row12133Orientation.signs 19 0xb13232b1b231b321324021304210321021bab398b198ba85a285938442b343814081ba71a841) = box12133_10_gram91_run0 :=
  box12133_10_gram91_run0_eq

def box12133_10_gram91 : Tree 12 := .close 19 0xb13232b1b231b321324021304210321021bab398b198ba85a285938442b343814081ba71a841
private theorem box12133_10_gram91_checked : box12133_10_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram90_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram91_run (by decide +kernel)

private def box12133_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram90_right.bind (run row12133Orientation.signs 13 0xb13232b1b2312130321021bab398b198ba85a2859381ba71a841))).map Grid.toRows)
private def box12133_10_gram92_run0 : Option (Grid 12) := box12133_10_gram92_run0Rows.map Grid.ofRows
private theorem box12133_10_gram92_run0_eq : (box12133_10_gram90_right.bind (run row12133Orientation.signs 13 0xb13232b1b2312130321021bab398b198ba85a2859381ba71a841)) = box12133_10_gram92_run0 := by decide +kernel

private theorem box12133_10_gram92_run : box12133_10_gram90_right.bind (run row12133Orientation.signs 13 0xb13232b1b2312130321021bab398b198ba85a2859381ba71a841) = box12133_10_gram92_run0 :=
  box12133_10_gram92_run0_eq

def box12133_10_gram92 : Tree 12 := .close 13 0xb13232b1b2312130321021bab398b198ba85a2859381ba71a841
private theorem box12133_10_gram92_checked : box12133_10_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram90_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram92_run (by decide +kernel)

def box12133_10_gram90 : Tree 12 := .split 3 0x8240ba81a841 1 8 (129428272864710) box12133_10_gram91 box12133_10_gram92
private theorem box12133_10_gram90_checked : box12133_10_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram88_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram90_run box12133_10_gram90_left_eq box12133_10_gram90_right_eq box12133_10_gram91_checked box12133_10_gram92_checked

def box12133_10_gram88 : Tree 12 := .split 28 0x324042102130324042102130324042102130324042102130324042102130b3989381b731b5803240b498b198b09893849184908443814081 1 10 (35871091317407) box12133_10_gram89 box12133_10_gram90
private theorem box12133_10_gram88_checked : box12133_10_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram87_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram88_run box12133_10_gram88_left_eq box12133_10_gram88_right_eq box12133_10_gram89_checked box12133_10_gram90_checked

private def box12133_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram87_right.bind (run row12133Orientation.signs 19 0xb3212130321021b3324021404320b384b18442b332404210b498b398b1989384438140812130))).map Grid.toRows)
private def box12133_10_gram93_run0 : Option (Grid 12) := box12133_10_gram93_run0Rows.map Grid.ofRows
private theorem box12133_10_gram93_run0_eq : (box12133_10_gram87_right.bind (run row12133Orientation.signs 19 0xb3212130321021b3324021404320b384b18442b332404210b498b398b1989384438140812130)) = box12133_10_gram93_run0 := by decide +kernel

private theorem box12133_10_gram93_run : box12133_10_gram87_right.bind (run row12133Orientation.signs 19 0xb3212130321021b3324021404320b384b18442b332404210b498b398b1989384438140812130) = box12133_10_gram93_run0 :=
  box12133_10_gram93_run0_eq

def box12133_10_gram93 : Tree 12 := .close 19 0xb3212130321021b3324021404320b384b18442b332404210b498b398b1989384438140812130
private theorem box12133_10_gram93_checked : box12133_10_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram87_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram93_run (by decide +kernel)

def box12133_10_gram87 : Tree 12 := .split 19 0x3240421021303240421021303240421021303240421042a19081903193849381438140818031 4 8 (43485513874193) box12133_10_gram88 box12133_10_gram93
private theorem box12133_10_gram87_checked : box12133_10_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram86_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram87_run box12133_10_gram87_left_eq box12133_10_gram87_right_eq box12133_10_gram88_checked box12133_10_gram93_checked

private def box12133_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram86_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_10_gram94_run0 : Option (Grid 12) := box12133_10_gram94_run0Rows.map Grid.ofRows
private theorem box12133_10_gram94_run0_eq : (box12133_10_gram86_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_10_gram94_run0 := by decide +kernel

private theorem box12133_10_gram94_run : box12133_10_gram86_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_10_gram94_run0 :=
  box12133_10_gram94_run0_eq

private def box12133_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram94_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram94_left : Option (Grid 12) := box12133_10_gram94_leftRows.map Grid.ofRows
private theorem box12133_10_gram94_left_eq : splitChild? row12133Orientation.signs box12133_10_gram94_run0 0 0 4 8 (43485513874193) false = box12133_10_gram94_left := by decide +kernel

private def box12133_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram94_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram94_right : Option (Grid 12) := box12133_10_gram94_rightRows.map Grid.ofRows
private theorem box12133_10_gram94_right_eq : splitChild? row12133Orientation.signs box12133_10_gram94_run0 0 0 4 8 (43485513874193) true = box12133_10_gram94_right := by decide +kernel

private def box12133_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram94_left.bind (run row12133Orientation.signs 9 0xb731b0319031b498b398b198938491844381))).map Grid.toRows)
private def box12133_10_gram95_run0 : Option (Grid 12) := box12133_10_gram95_run0Rows.map Grid.ofRows
private theorem box12133_10_gram95_run0_eq : (box12133_10_gram94_left.bind (run row12133Orientation.signs 9 0xb731b0319031b498b398b198938491844381)) = box12133_10_gram95_run0 := by decide +kernel

private theorem box12133_10_gram95_run : box12133_10_gram94_left.bind (run row12133Orientation.signs 9 0xb731b0319031b498b398b198938491844381) = box12133_10_gram95_run0 :=
  box12133_10_gram95_run0_eq

private def box12133_10_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram95_run0 0 0 1 10 (35871091317407) false).map Grid.toRows)
private def box12133_10_gram95_left : Option (Grid 12) := box12133_10_gram95_leftRows.map Grid.ofRows
private theorem box12133_10_gram95_left_eq : splitChild? row12133Orientation.signs box12133_10_gram95_run0 0 0 1 10 (35871091317407) false = box12133_10_gram95_left := by decide +kernel

private def box12133_10_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram95_run0 0 0 1 10 (35871091317407) true).map Grid.toRows)
private def box12133_10_gram95_right : Option (Grid 12) := box12133_10_gram95_rightRows.map Grid.ofRows
private theorem box12133_10_gram95_right_eq : splitChild? row12133Orientation.signs box12133_10_gram95_run0 0 0 1 10 (35871091317407) true = box12133_10_gram95_right := by decide +kernel

private def box12133_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram95_left.bind (run row12133Orientation.signs 20 0x72b6b27172b6b27172b6b27172b6b27172b670b3a073a3b1b7a1b2a1ba7170b3b7a1ba81ba41a841))).map Grid.toRows)
private def box12133_10_gram96_run0 : Option (Grid 12) := box12133_10_gram96_run0Rows.map Grid.ofRows
private theorem box12133_10_gram96_run0_eq : (box12133_10_gram95_left.bind (run row12133Orientation.signs 20 0x72b6b27172b6b27172b6b27172b6b27172b670b3a073a3b1b7a1b2a1ba7170b3b7a1ba81ba41a841)) = box12133_10_gram96_run0 := by decide +kernel

private theorem box12133_10_gram96_run : box12133_10_gram95_left.bind (run row12133Orientation.signs 20 0x72b6b27172b6b27172b6b27172b6b27172b670b3a073a3b1b7a1b2a1ba7170b3b7a1ba81ba41a841) = box12133_10_gram96_run0 :=
  box12133_10_gram96_run0_eq

private def box12133_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram96_run0 0 0 1 8 (151834960079014) false).map Grid.toRows)
private def box12133_10_gram96_left : Option (Grid 12) := box12133_10_gram96_leftRows.map Grid.ofRows
private theorem box12133_10_gram96_left_eq : splitChild? row12133Orientation.signs box12133_10_gram96_run0 0 0 1 8 (151834960079014) false = box12133_10_gram96_left := by decide +kernel

private def box12133_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram96_run0 0 0 1 8 (151834960079014) true).map Grid.toRows)
private def box12133_10_gram96_right : Option (Grid 12) := box12133_10_gram96_rightRows.map Grid.ofRows
private theorem box12133_10_gram96_right_eq : splitChild? row12133Orientation.signs box12133_10_gram96_run0 0 0 1 8 (151834960079014) true = box12133_10_gram96_right := by decide +kernel

private def box12133_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram96_left.bind (run row12133Orientation.signs 27 0x60b26072b062b2312130321021b772b6b7a670b36072b7a170a1ba71b271ba41a041b731b398b198b09872b6938190814081b2718031))).map Grid.toRows)
private def box12133_10_gram97_run0 : Option (Grid 12) := box12133_10_gram97_run0Rows.map Grid.ofRows
private theorem box12133_10_gram97_run0_eq : (box12133_10_gram96_left.bind (run row12133Orientation.signs 27 0x60b26072b062b2312130321021b772b6b7a670b36072b7a170a1ba71b271ba41a041b731b398b198b09872b6938190814081b2718031)) = box12133_10_gram97_run0 := by decide +kernel

private theorem box12133_10_gram97_run : box12133_10_gram96_left.bind (run row12133Orientation.signs 27 0x60b26072b062b2312130321021b772b6b7a670b36072b7a170a1ba71b271ba41a041b731b398b198b09872b6938190814081b2718031) = box12133_10_gram97_run0 :=
  box12133_10_gram97_run0_eq

def box12133_10_gram97 : Tree 12 := .close 27 0x60b26072b062b2312130321021b772b6b7a670b36072b7a170a1ba71b271ba41a041b731b398b198b09872b6938190814081b2718031
private theorem box12133_10_gram97_checked : box12133_10_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram96_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram97_run (by decide +kernel)

private def box12133_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram96_right.bind (run row12133Orientation.signs 26 0xb062b23121303210b398b09821b7b7a66072a6b772b670b3b7a19381ba71b271ba41b7319031b198b09872b691849081b2718031))).map Grid.toRows)
private def box12133_10_gram98_run0 : Option (Grid 12) := box12133_10_gram98_run0Rows.map Grid.ofRows
private theorem box12133_10_gram98_run0_eq : (box12133_10_gram96_right.bind (run row12133Orientation.signs 26 0xb062b23121303210b398b09821b7b7a66072a6b772b670b3b7a19381ba71b271ba41b7319031b198b09872b691849081b2718031)) = box12133_10_gram98_run0 := by decide +kernel

private theorem box12133_10_gram98_run : box12133_10_gram96_right.bind (run row12133Orientation.signs 26 0xb062b23121303210b398b09821b7b7a66072a6b772b670b3b7a19381ba71b271ba41b7319031b198b09872b691849081b2718031) = box12133_10_gram98_run0 :=
  box12133_10_gram98_run0_eq

def box12133_10_gram98 : Tree 12 := .close 26 0xb062b23121303210b398b09821b7b7a66072a6b772b670b3b7a19381ba71b271ba41b7319031b198b09872b691849081b2718031
private theorem box12133_10_gram98_checked : box12133_10_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram96_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram98_run (by decide +kernel)

def box12133_10_gram96 : Tree 12 := .split 20 0x72b6b27172b6b27172b6b27172b6b27172b670b3a073a3b1b7a1b2a1ba7170b3b7a1ba81ba41a841 1 8 (151834960079014) box12133_10_gram97 box12133_10_gram98
private theorem box12133_10_gram96_checked : box12133_10_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram95_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram96_run box12133_10_gram96_left_eq box12133_10_gram96_right_eq box12133_10_gram97_checked box12133_10_gram98_checked

private def box12133_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram95_right.bind (run row12133Orientation.signs 3 0x42a1ba81a841))).map Grid.toRows)
private def box12133_10_gram99_run0 : Option (Grid 12) := box12133_10_gram99_run0Rows.map Grid.ofRows
private theorem box12133_10_gram99_run0_eq : (box12133_10_gram95_right.bind (run row12133Orientation.signs 3 0x42a1ba81a841)) = box12133_10_gram99_run0 := by decide +kernel

private theorem box12133_10_gram99_run : box12133_10_gram95_right.bind (run row12133Orientation.signs 3 0x42a1ba81a841) = box12133_10_gram99_run0 :=
  box12133_10_gram99_run0_eq

private def box12133_10_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram99_run0 0 0 1 8 (151834960079014) false).map Grid.toRows)
private def box12133_10_gram99_left : Option (Grid 12) := box12133_10_gram99_leftRows.map Grid.ofRows
private theorem box12133_10_gram99_left_eq : splitChild? row12133Orientation.signs box12133_10_gram99_run0 0 0 1 8 (151834960079014) false = box12133_10_gram99_left := by decide +kernel

private def box12133_10_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram99_run0 0 0 1 8 (151834960079014) true).map Grid.toRows)
private def box12133_10_gram99_right : Option (Grid 12) := box12133_10_gram99_rightRows.map Grid.ofRows
private theorem box12133_10_gram99_right_eq : splitChild? row12133Orientation.signs box12133_10_gram99_run0 0 0 1 8 (151834960079014) true = box12133_10_gram99_right := by decide +kernel

private def box12133_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram99_left.bind (run row12133Orientation.signs 29 0x821082a521b3a2b12130321021b772b6b7a1b23132402130ba8542b3b481ba71b731b58032404210b398b198b0989381438190814081a8418031))).map Grid.toRows)
private def box12133_10_gram100_run0 : Option (Grid 12) := box12133_10_gram100_run0Rows.map Grid.ofRows
private theorem box12133_10_gram100_run0_eq : (box12133_10_gram99_left.bind (run row12133Orientation.signs 29 0x821082a521b3a2b12130321021b772b6b7a1b23132402130ba8542b3b481ba71b731b58032404210b398b198b0989381438190814081a8418031)) = box12133_10_gram100_run0 := by decide +kernel

private theorem box12133_10_gram100_run : box12133_10_gram99_left.bind (run row12133Orientation.signs 29 0x821082a521b3a2b12130321021b772b6b7a1b23132402130ba8542b3b481ba71b731b58032404210b398b198b0989381438190814081a8418031) = box12133_10_gram100_run0 :=
  box12133_10_gram100_run0_eq

def box12133_10_gram100 : Tree 12 := .close 29 0x821082a521b3a2b12130321021b772b6b7a1b23132402130ba8542b3b481ba71b731b58032404210b398b198b0989381438190814081a8418031
private theorem box12133_10_gram100_checked : box12133_10_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram99_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram100_run (by decide +kernel)

private def box12133_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram99_right.bind (run row12133Orientation.signs 23 0x71522130321021ba72b6b7a175a1b2a1ba51a25151a9ba855183a941b58053805398b1989184ba819381a8418031))).map Grid.toRows)
private def box12133_10_gram101_run0 : Option (Grid 12) := box12133_10_gram101_run0Rows.map Grid.ofRows
private theorem box12133_10_gram101_run0_eq : (box12133_10_gram99_right.bind (run row12133Orientation.signs 23 0x71522130321021ba72b6b7a175a1b2a1ba51a25151a9ba855183a941b58053805398b1989184ba819381a8418031)) = box12133_10_gram101_run0 := by decide +kernel

private theorem box12133_10_gram101_run : box12133_10_gram99_right.bind (run row12133Orientation.signs 23 0x71522130321021ba72b6b7a175a1b2a1ba51a25151a9ba855183a941b58053805398b1989184ba819381a8418031) = box12133_10_gram101_run0 :=
  box12133_10_gram101_run0_eq

def box12133_10_gram101 : Tree 12 := .close 23 0x71522130321021ba72b6b7a175a1b2a1ba51a25151a9ba855183a941b58053805398b1989184ba819381a8418031
private theorem box12133_10_gram101_checked : box12133_10_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram99_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram101_run (by decide +kernel)

def box12133_10_gram99 : Tree 12 := .split 3 0x42a1ba81a841 1 8 (151834960079014) box12133_10_gram100 box12133_10_gram101
private theorem box12133_10_gram99_checked : box12133_10_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram95_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram99_run box12133_10_gram99_left_eq box12133_10_gram99_right_eq box12133_10_gram100_checked box12133_10_gram101_checked

def box12133_10_gram95 : Tree 12 := .split 9 0xb731b0319031b498b398b198938491844381 1 10 (35871091317407) box12133_10_gram96 box12133_10_gram99
private theorem box12133_10_gram95_checked : box12133_10_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram94_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram95_run box12133_10_gram95_left_eq box12133_10_gram95_right_eq box12133_10_gram96_checked box12133_10_gram99_checked

private def box12133_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram94_right.bind (run row12133Orientation.signs 10 0xb580b384b184b084b4985398b198938443814081))).map Grid.toRows)
private def box12133_10_gram102_run0 : Option (Grid 12) := box12133_10_gram102_run0Rows.map Grid.ofRows
private theorem box12133_10_gram102_run0_eq : (box12133_10_gram94_right.bind (run row12133Orientation.signs 10 0xb580b384b184b084b4985398b198938443814081)) = box12133_10_gram102_run0 := by decide +kernel

private theorem box12133_10_gram102_run : box12133_10_gram94_right.bind (run row12133Orientation.signs 10 0xb580b384b184b084b4985398b198938443814081) = box12133_10_gram102_run0 :=
  box12133_10_gram102_run0_eq

private def box12133_10_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram102_run0 0 0 1 10 (35871091317407) false).map Grid.toRows)
private def box12133_10_gram102_left : Option (Grid 12) := box12133_10_gram102_leftRows.map Grid.ofRows
private theorem box12133_10_gram102_left_eq : splitChild? row12133Orientation.signs box12133_10_gram102_run0 0 0 1 10 (35871091317407) false = box12133_10_gram102_left := by decide +kernel

private def box12133_10_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram102_run0 0 0 1 10 (35871091317407) true).map Grid.toRows)
private def box12133_10_gram102_right : Option (Grid 12) := box12133_10_gram102_rightRows.map Grid.ofRows
private theorem box12133_10_gram102_right_eq : splitChild? row12133Orientation.signs box12133_10_gram102_run0 0 0 1 10 (35871091317407) true = box12133_10_gram102_right := by decide +kernel

private def box12133_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram102_left.bind (run row12133Orientation.signs 14 0x87b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba8442a1ba41a841))).map Grid.toRows)
private def box12133_10_gram103_run0 : Option (Grid 12) := box12133_10_gram103_run0Rows.map Grid.ofRows
private theorem box12133_10_gram103_run0_eq : (box12133_10_gram102_left.bind (run row12133Orientation.signs 14 0x87b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba8442a1ba41a841)) = box12133_10_gram103_run0 := by decide +kernel

private theorem box12133_10_gram103_run : box12133_10_gram102_left.bind (run row12133Orientation.signs 14 0x87b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba8442a1ba41a841) = box12133_10_gram103_run0 :=
  box12133_10_gram103_run0_eq

private def box12133_10_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram103_run0 0 0 1 8 (151834960079014) false).map Grid.toRows)
private def box12133_10_gram103_left : Option (Grid 12) := box12133_10_gram103_leftRows.map Grid.ofRows
private theorem box12133_10_gram103_left_eq : splitChild? row12133Orientation.signs box12133_10_gram103_run0 0 0 1 8 (151834960079014) false = box12133_10_gram103_left := by decide +kernel

private def box12133_10_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram103_run0 0 0 1 8 (151834960079014) true).map Grid.toRows)
private def box12133_10_gram103_right : Option (Grid 12) := box12133_10_gram103_rightRows.map Grid.ofRows
private theorem box12133_10_gram103_right_eq : splitChild? row12133Orientation.signs box12133_10_gram103_run0 0 0 1 8 (151834960079014) true = box12133_10_gram103_right := by decide +kernel

private def box12133_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram103_left.bind (run row12133Orientation.signs 14 0xb07660b3b7a1ba71b731b1989184b084708387a14081a871a8418031))).map Grid.toRows)
private def box12133_10_gram104_run0 : Option (Grid 12) := box12133_10_gram104_run0Rows.map Grid.ofRows
private theorem box12133_10_gram104_run0_eq : (box12133_10_gram103_left.bind (run row12133Orientation.signs 14 0xb07660b3b7a1ba71b731b1989184b084708387a14081a871a8418031)) = box12133_10_gram104_run0 := by decide +kernel

private theorem box12133_10_gram104_run : box12133_10_gram103_left.bind (run row12133Orientation.signs 14 0xb07660b3b7a1ba71b731b1989184b084708387a14081a871a8418031) = box12133_10_gram104_run0 :=
  box12133_10_gram104_run0_eq

def box12133_10_gram104 : Tree 12 := .close 14 0xb07660b3b7a1ba71b731b1989184b084708387a14081a871a8418031
private theorem box12133_10_gram104_checked : box12133_10_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram103_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram104_run (by decide +kernel)

private def box12133_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram103_right.bind (run row12133Orientation.signs 32 0x7185517275a121303210518772b6b7a187a175a1a871b231324021402130ba8587b342b35183b7a1ba71a871b731b580324042105398b198ba85b3849384b18443814081a8418031))).map Grid.toRows)
private def box12133_10_gram105_run0 : Option (Grid 12) := box12133_10_gram105_run0Rows.map Grid.ofRows
private theorem box12133_10_gram105_run0_eq : (box12133_10_gram103_right.bind (run row12133Orientation.signs 32 0x7185517275a121303210518772b6b7a187a175a1a871b231324021402130ba8587b342b35183b7a1ba71a871b731b580324042105398b198ba85b3849384b18443814081a8418031)) = box12133_10_gram105_run0 := by decide +kernel

private def box12133_10_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram105_run0.bind (run row12133Orientation.signs 4 0x7185517275a12130))).map Grid.toRows)
private def box12133_10_gram105_run32 : Option (Grid 12) := box12133_10_gram105_run32Rows.map Grid.ofRows
private theorem box12133_10_gram105_run32_eq : (box12133_10_gram105_run0.bind (run row12133Orientation.signs 4 0x7185517275a12130)) = box12133_10_gram105_run32 := by decide +kernel

private theorem box12133_10_gram105_run : box12133_10_gram103_right.bind (run row12133Orientation.signs 36 0x7185517275a121303210518772b6b7a187a175a1a871b231324021402130ba8587b342b35183b7a1ba71a871b731b580324042105398b198ba85b3849384b18443814081a8418031) = box12133_10_gram105_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x7185517275a121303210518772b6b7a187a175a1a871b231324021402130ba8587b342b35183b7a1ba71a871b731b580324042105398b198ba85b3849384b18443814081a8418031 box12133_10_gram105_run0_eq (box12133_10_gram105_run32_eq)

def box12133_10_gram105 : Tree 12 := .close 36 0x7185517275a121303210518772b6b7a187a175a1a871b231324021402130ba8587b342b35183b7a1ba71a871b731b580324042105398b198ba85b3849384b18443814081a8418031
private theorem box12133_10_gram105_checked : box12133_10_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram103_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram105_run (by decide +kernel)

def box12133_10_gram103 : Tree 12 := .split 14 0x87b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba8442a1ba41a841 1 8 (151834960079014) box12133_10_gram104 box12133_10_gram105
private theorem box12133_10_gram103_checked : box12133_10_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram102_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram103_run box12133_10_gram103_left_eq box12133_10_gram103_right_eq box12133_10_gram104_checked box12133_10_gram105_checked

private def box12133_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram102_right.bind (run row12133Orientation.signs 2 0x54b842a1))).map Grid.toRows)
private def box12133_10_gram106_run0 : Option (Grid 12) := box12133_10_gram106_run0Rows.map Grid.ofRows
private theorem box12133_10_gram106_run0_eq : (box12133_10_gram102_right.bind (run row12133Orientation.signs 2 0x54b842a1)) = box12133_10_gram106_run0 := by decide +kernel

private theorem box12133_10_gram106_run : box12133_10_gram102_right.bind (run row12133Orientation.signs 2 0x54b842a1) = box12133_10_gram106_run0 :=
  box12133_10_gram106_run0_eq

private def box12133_10_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram106_run0 0 0 1 8 (151834960079014) false).map Grid.toRows)
private def box12133_10_gram106_left : Option (Grid 12) := box12133_10_gram106_leftRows.map Grid.ofRows
private theorem box12133_10_gram106_left_eq : splitChild? row12133Orientation.signs box12133_10_gram106_run0 0 0 1 8 (151834960079014) false = box12133_10_gram106_left := by decide +kernel

private def box12133_10_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram106_run0 0 0 1 8 (151834960079014) true).map Grid.toRows)
private def box12133_10_gram106_right : Option (Grid 12) := box12133_10_gram106_rightRows.map Grid.ofRows
private theorem box12133_10_gram106_right_eq : splitChild? row12133Orientation.signs box12133_10_gram106_run0 0 0 1 8 (151834960079014) true = box12133_10_gram106_right := by decide +kernel

private def box12133_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram106_left.bind (run row12133Orientation.signs 29 0xb076b08470b340b3b062b7a1b231324021402130ba8542b360b3b5a1ba71b73132404210b198ba8551a4ba849184b084518343814081a8418031))).map Grid.toRows)
private def box12133_10_gram107_run0 : Option (Grid 12) := box12133_10_gram107_run0Rows.map Grid.ofRows
private theorem box12133_10_gram107_run0_eq : (box12133_10_gram106_left.bind (run row12133Orientation.signs 29 0xb076b08470b340b3b062b7a1b231324021402130ba8542b360b3b5a1ba71b73132404210b198ba8551a4ba849184b084518343814081a8418031)) = box12133_10_gram107_run0 := by decide +kernel

private theorem box12133_10_gram107_run : box12133_10_gram106_left.bind (run row12133Orientation.signs 29 0xb076b08470b340b3b062b7a1b231324021402130ba8542b360b3b5a1ba71b73132404210b198ba8551a4ba849184b084518343814081a8418031) = box12133_10_gram107_run0 :=
  box12133_10_gram107_run0_eq

def box12133_10_gram107 : Tree 12 := .close 29 0xb076b08470b340b3b062b7a1b231324021402130ba8542b360b3b5a1ba71b73132404210b198ba8551a4ba849184b084518343814081a8418031
private theorem box12133_10_gram107_checked : box12133_10_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram106_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram107_run (by decide +kernel)

private def box12133_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram106_right.bind (run row12133Orientation.signs 30 0x715275a12140213072b651a442b3b7a1b23132402140213054b8ba8542b3b5a1b73132404210b198ba8551a4ba84b384b184518343814081a8418031))).map Grid.toRows)
private def box12133_10_gram108_run0 : Option (Grid 12) := box12133_10_gram108_run0Rows.map Grid.ofRows
private theorem box12133_10_gram108_run0_eq : (box12133_10_gram106_right.bind (run row12133Orientation.signs 30 0x715275a12140213072b651a442b3b7a1b23132402140213054b8ba8542b3b5a1b73132404210b198ba8551a4ba84b384b184518343814081a8418031)) = box12133_10_gram108_run0 := by decide +kernel

private theorem box12133_10_gram108_run : box12133_10_gram106_right.bind (run row12133Orientation.signs 30 0x715275a12140213072b651a442b3b7a1b23132402140213054b8ba8542b3b5a1b73132404210b198ba8551a4ba84b384b184518343814081a8418031) = box12133_10_gram108_run0 :=
  box12133_10_gram108_run0_eq

def box12133_10_gram108 : Tree 12 := .close 30 0x715275a12140213072b651a442b3b7a1b23132402140213054b8ba8542b3b5a1b73132404210b198ba8551a4ba84b384b184518343814081a8418031
private theorem box12133_10_gram108_checked : box12133_10_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram106_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram108_run (by decide +kernel)

def box12133_10_gram106 : Tree 12 := .split 2 0x54b842a1 1 8 (151834960079014) box12133_10_gram107 box12133_10_gram108
private theorem box12133_10_gram106_checked : box12133_10_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram102_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram106_run box12133_10_gram106_left_eq box12133_10_gram106_right_eq box12133_10_gram107_checked box12133_10_gram108_checked

def box12133_10_gram102 : Tree 12 := .split 10 0xb580b384b184b084b4985398b198938443814081 1 10 (35871091317407) box12133_10_gram103 box12133_10_gram106
private theorem box12133_10_gram102_checked : box12133_10_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram94_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram102_run box12133_10_gram102_left_eq box12133_10_gram102_right_eq box12133_10_gram103_checked box12133_10_gram106_checked

def box12133_10_gram94 : Tree 12 := .split 1 0x8031 4 8 (43485513874193) box12133_10_gram95 box12133_10_gram102
private theorem box12133_10_gram94_checked : box12133_10_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram86_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram94_run box12133_10_gram94_left_eq box12133_10_gram94_right_eq box12133_10_gram95_checked box12133_10_gram102_checked

def box12133_10_gram86 : Tree 12 := .split 0 0x0 1 8 (140631616471862) box12133_10_gram87 box12133_10_gram94
private theorem box12133_10_gram86_checked : box12133_10_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram85_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram86_run box12133_10_gram86_left_eq box12133_10_gram86_right_eq box12133_10_gram87_checked box12133_10_gram94_checked

private theorem box12133_10_gram109_run : box12133_10_gram85_right.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram85_right :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram85_right

private def box12133_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram85_right 0 0 1 8 (140631616471862) false).map Grid.toRows)
private def box12133_10_gram109_left : Option (Grid 12) := box12133_10_gram109_leftRows.map Grid.ofRows
private theorem box12133_10_gram109_left_eq : splitChild? row12133Orientation.signs box12133_10_gram85_right 0 0 1 8 (140631616471862) false = box12133_10_gram109_left := by decide +kernel

private def box12133_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram85_right 0 0 1 8 (140631616471862) true).map Grid.toRows)
private def box12133_10_gram109_right : Option (Grid 12) := box12133_10_gram109_rightRows.map Grid.ofRows
private theorem box12133_10_gram109_right_eq : splitChild? row12133Orientation.signs box12133_10_gram85_right 0 0 1 8 (140631616471862) true = box12133_10_gram109_right := by decide +kernel

private def box12133_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram109_left.bind (run row12133Orientation.signs 11 0x3240421042a190819031b19893849381438140818031))).map Grid.toRows)
private def box12133_10_gram110_run0 : Option (Grid 12) := box12133_10_gram110_run0Rows.map Grid.ofRows
private theorem box12133_10_gram110_run0_eq : (box12133_10_gram109_left.bind (run row12133Orientation.signs 11 0x3240421042a190819031b19893849381438140818031)) = box12133_10_gram110_run0 := by decide +kernel

private theorem box12133_10_gram110_run : box12133_10_gram109_left.bind (run row12133Orientation.signs 11 0x3240421042a190819031b19893849381438140818031) = box12133_10_gram110_run0 :=
  box12133_10_gram110_run0_eq

private def box12133_10_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram110_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram110_left : Option (Grid 12) := box12133_10_gram110_leftRows.map Grid.ofRows
private theorem box12133_10_gram110_left_eq : splitChild? row12133Orientation.signs box12133_10_gram110_run0 0 0 4 8 (43485513874193) false = box12133_10_gram110_left := by decide +kernel

private def box12133_10_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram110_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram110_right : Option (Grid 12) := box12133_10_gram110_rightRows.map Grid.ofRows
private theorem box12133_10_gram110_right_eq : splitChild? row12133Orientation.signs box12133_10_gram110_run0 0 0 4 8 (43485513874193) true = box12133_10_gram110_right := by decide +kernel

private def box12133_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram110_left.bind (run row12133Orientation.signs 20 0x324042a1213054b8b398b731b5803240b498b198b09893849184908442a1ba8143814081a8412130))).map Grid.toRows)
private def box12133_10_gram111_run0 : Option (Grid 12) := box12133_10_gram111_run0Rows.map Grid.ofRows
private theorem box12133_10_gram111_run0_eq : (box12133_10_gram110_left.bind (run row12133Orientation.signs 20 0x324042a1213054b8b398b731b5803240b498b198b09893849184908442a1ba8143814081a8412130)) = box12133_10_gram111_run0 := by decide +kernel

private theorem box12133_10_gram111_run : box12133_10_gram110_left.bind (run row12133Orientation.signs 20 0x324042a1213054b8b398b731b5803240b498b198b09893849184908442a1ba8143814081a8412130) = box12133_10_gram111_run0 :=
  box12133_10_gram111_run0_eq

private def box12133_10_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram111_run0 0 0 1 10 (58801836223723) false).map Grid.toRows)
private def box12133_10_gram111_left : Option (Grid 12) := box12133_10_gram111_leftRows.map Grid.ofRows
private theorem box12133_10_gram111_left_eq : splitChild? row12133Orientation.signs box12133_10_gram111_run0 0 0 1 10 (58801836223723) false = box12133_10_gram111_left := by decide +kernel

private def box12133_10_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram111_run0 0 0 1 10 (58801836223723) true).map Grid.toRows)
private def box12133_10_gram111_right : Option (Grid 12) := box12133_10_gram111_rightRows.map Grid.ofRows
private theorem box12133_10_gram111_right_eq : splitChild? row12133Orientation.signs box12133_10_gram111_run0 0 0 1 10 (58801836223723) true = box12133_10_gram111_right := by decide +kernel

private def box12133_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram111_left.bind (run row12133Orientation.signs 30 0x213032404210213032404210213042b3324042b88240421042b8b2a142a12130a285824382403240421042a1213032404210ba8542a1ba71a8412130))).map Grid.toRows)
private def box12133_10_gram112_run0 : Option (Grid 12) := box12133_10_gram112_run0Rows.map Grid.ofRows
private theorem box12133_10_gram112_run0_eq : (box12133_10_gram111_left.bind (run row12133Orientation.signs 30 0x213032404210213032404210213042b3324042b88240421042b8b2a142a12130a285824382403240421042a1213032404210ba8542a1ba71a8412130)) = box12133_10_gram112_run0 := by decide +kernel

private theorem box12133_10_gram112_run : box12133_10_gram111_left.bind (run row12133Orientation.signs 30 0x213032404210213032404210213042b3324042b88240421042b8b2a142a12130a285824382403240421042a1213032404210ba8542a1ba71a8412130) = box12133_10_gram112_run0 :=
  box12133_10_gram112_run0_eq

private def box12133_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram112_run0 0 0 1 8 (129428272864710) false).map Grid.toRows)
private def box12133_10_gram112_left : Option (Grid 12) := box12133_10_gram112_leftRows.map Grid.ofRows
private theorem box12133_10_gram112_left_eq : splitChild? row12133Orientation.signs box12133_10_gram112_run0 0 0 1 8 (129428272864710) false = box12133_10_gram112_left := by decide +kernel

private def box12133_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram112_run0 0 0 1 8 (129428272864710) true).map Grid.toRows)
private def box12133_10_gram112_right : Option (Grid 12) := box12133_10_gram112_rightRows.map Grid.ofRows
private theorem box12133_10_gram112_right_eq : splitChild? row12133Orientation.signs box12133_10_gram112_run0 0 0 1 8 (129428272864710) true = box12133_10_gram112_right := by decide +kernel

private def box12133_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram112_left.bind (run row12133Orientation.signs 13 0xb13232b1b2a12130321021bab398b198ba85a2859381a8418240))).map Grid.toRows)
private def box12133_10_gram113_run0 : Option (Grid 12) := box12133_10_gram113_run0Rows.map Grid.ofRows
private theorem box12133_10_gram113_run0_eq : (box12133_10_gram112_left.bind (run row12133Orientation.signs 13 0xb13232b1b2a12130321021bab398b198ba85a2859381a8418240)) = box12133_10_gram113_run0 := by decide +kernel

private theorem box12133_10_gram113_run : box12133_10_gram112_left.bind (run row12133Orientation.signs 13 0xb13232b1b2a12130321021bab398b198ba85a2859381a8418240) = box12133_10_gram113_run0 :=
  box12133_10_gram113_run0_eq

def box12133_10_gram113 : Tree 12 := .close 13 0xb13232b1b2a12130321021bab398b198ba85a2859381a8418240
private theorem box12133_10_gram113_checked : box12133_10_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram112_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram113_run (by decide +kernel)

private def box12133_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram112_right.bind (run row12133Orientation.signs 15 0xa2b1ba71b731b3212130321021bab198ba85a2859184ba81a84182404210))).map Grid.toRows)
private def box12133_10_gram114_run0 : Option (Grid 12) := box12133_10_gram114_run0Rows.map Grid.ofRows
private theorem box12133_10_gram114_run0_eq : (box12133_10_gram112_right.bind (run row12133Orientation.signs 15 0xa2b1ba71b731b3212130321021bab198ba85a2859184ba81a84182404210)) = box12133_10_gram114_run0 := by decide +kernel

private theorem box12133_10_gram114_run : box12133_10_gram112_right.bind (run row12133Orientation.signs 15 0xa2b1ba71b731b3212130321021bab198ba85a2859184ba81a84182404210) = box12133_10_gram114_run0 :=
  box12133_10_gram114_run0_eq

def box12133_10_gram114 : Tree 12 := .close 15 0xa2b1ba71b731b3212130321021bab198ba85a2859184ba81a84182404210
private theorem box12133_10_gram114_checked : box12133_10_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram112_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram114_run (by decide +kernel)

def box12133_10_gram112 : Tree 12 := .split 30 0x213032404210213032404210213042b3324042b88240421042b8b2a142a12130a285824382403240421042a1213032404210ba8542a1ba71a8412130 1 8 (129428272864710) box12133_10_gram113 box12133_10_gram114
private theorem box12133_10_gram112_checked : box12133_10_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram111_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram112_run box12133_10_gram112_left_eq box12133_10_gram112_right_eq box12133_10_gram113_checked box12133_10_gram114_checked

private def box12133_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram111_right.bind (run row12133Orientation.signs 3 0x324051a442a1))).map Grid.toRows)
private def box12133_10_gram115_run0 : Option (Grid 12) := box12133_10_gram115_run0Rows.map Grid.ofRows
private theorem box12133_10_gram115_run0_eq : (box12133_10_gram111_right.bind (run row12133Orientation.signs 3 0x324051a442a1)) = box12133_10_gram115_run0 := by decide +kernel

private theorem box12133_10_gram115_run : box12133_10_gram111_right.bind (run row12133Orientation.signs 3 0x324051a442a1) = box12133_10_gram115_run0 :=
  box12133_10_gram115_run0_eq

private def box12133_10_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram115_run0 0 0 1 8 (129428272864710) false).map Grid.toRows)
private def box12133_10_gram115_left : Option (Grid 12) := box12133_10_gram115_leftRows.map Grid.ofRows
private theorem box12133_10_gram115_left_eq : splitChild? row12133Orientation.signs box12133_10_gram115_run0 0 0 1 8 (129428272864710) false = box12133_10_gram115_left := by decide +kernel

private def box12133_10_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram115_run0 0 0 1 8 (129428272864710) true).map Grid.toRows)
private def box12133_10_gram115_right : Option (Grid 12) := box12133_10_gram115_rightRows.map Grid.ofRows
private theorem box12133_10_gram115_right_eq : splitChild? row12133Orientation.signs box12133_10_gram115_run0 0 0 1 8 (129428272864710) true = box12133_10_gram115_right := by decide +kernel

private def box12133_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram115_left.bind (run row12133Orientation.signs 19 0xb3212130321021baba85a285b5a1ba818240421051b8b398b198ba8593814081a84180312130))).map Grid.toRows)
private def box12133_10_gram116_run0 : Option (Grid 12) := box12133_10_gram116_run0Rows.map Grid.ofRows
private theorem box12133_10_gram116_run0_eq : (box12133_10_gram115_left.bind (run row12133Orientation.signs 19 0xb3212130321021baba85a285b5a1ba818240421051b8b398b198ba8593814081a84180312130)) = box12133_10_gram116_run0 := by decide +kernel

private theorem box12133_10_gram116_run : box12133_10_gram115_left.bind (run row12133Orientation.signs 19 0xb3212130321021baba85a285b5a1ba818240421051b8b398b198ba8593814081a84180312130) = box12133_10_gram116_run0 :=
  box12133_10_gram116_run0_eq

def box12133_10_gram116 : Tree 12 := .close 19 0xb3212130321021baba85a285b5a1ba818240421051b8b398b198ba8593814081a84180312130
private theorem box12133_10_gram116_checked : box12133_10_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram115_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram116_run (by decide +kernel)

private def box12133_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram115_right.bind (run row12133Orientation.signs 24 0xb052b5a1b2a1a251213051a950a9ba85b5a1ba81a941a041324051b8b198b0985098ba859184908490814081a8418031))).map Grid.toRows)
private def box12133_10_gram117_run0 : Option (Grid 12) := box12133_10_gram117_run0Rows.map Grid.ofRows
private theorem box12133_10_gram117_run0_eq : (box12133_10_gram115_right.bind (run row12133Orientation.signs 24 0xb052b5a1b2a1a251213051a950a9ba85b5a1ba81a941a041324051b8b198b0985098ba859184908490814081a8418031)) = box12133_10_gram117_run0 := by decide +kernel

private theorem box12133_10_gram117_run : box12133_10_gram115_right.bind (run row12133Orientation.signs 24 0xb052b5a1b2a1a251213051a950a9ba85b5a1ba81a941a041324051b8b198b0985098ba859184908490814081a8418031) = box12133_10_gram117_run0 :=
  box12133_10_gram117_run0_eq

def box12133_10_gram117 : Tree 12 := .close 24 0xb052b5a1b2a1a251213051a950a9ba85b5a1ba81a941a041324051b8b198b0985098ba859184908490814081a8418031
private theorem box12133_10_gram117_checked : box12133_10_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram115_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram117_run (by decide +kernel)

def box12133_10_gram115 : Tree 12 := .split 3 0x324051a442a1 1 8 (129428272864710) box12133_10_gram116 box12133_10_gram117
private theorem box12133_10_gram115_checked : box12133_10_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram111_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram115_run box12133_10_gram115_left_eq box12133_10_gram115_right_eq box12133_10_gram116_checked box12133_10_gram117_checked

def box12133_10_gram111 : Tree 12 := .split 20 0x324042a1213054b8b398b731b5803240b498b198b09893849184908442a1ba8143814081a8412130 1 10 (58801836223723) box12133_10_gram112 box12133_10_gram115
private theorem box12133_10_gram111_checked : box12133_10_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram110_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram111_run box12133_10_gram111_left_eq box12133_10_gram111_right_eq box12133_10_gram112_checked box12133_10_gram115_checked

private def box12133_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram110_right.bind (run row12133Orientation.signs 28 0x40b880b440b3b062b2313240b130213040b842a5b0623240421054b860b3b24342a1b5802130b384b184b08432404210b498438140812130))).map Grid.toRows)
private def box12133_10_gram118_run0 : Option (Grid 12) := box12133_10_gram118_run0Rows.map Grid.ofRows
private theorem box12133_10_gram118_run0_eq : (box12133_10_gram110_right.bind (run row12133Orientation.signs 28 0x40b880b440b3b062b2313240b130213040b842a5b0623240421054b860b3b24342a1b5802130b384b184b08432404210b498438140812130)) = box12133_10_gram118_run0 := by decide +kernel

private theorem box12133_10_gram118_run : box12133_10_gram110_right.bind (run row12133Orientation.signs 28 0x40b880b440b3b062b2313240b130213040b842a5b0623240421054b860b3b24342a1b5802130b384b184b08432404210b498438140812130) = box12133_10_gram118_run0 :=
  box12133_10_gram118_run0_eq

def box12133_10_gram118 : Tree 12 := .close 28 0x40b880b440b3b062b2313240b130213040b842a5b0623240421054b860b3b24342a1b5802130b384b184b08432404210b498438140812130
private theorem box12133_10_gram118_checked : box12133_10_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram110_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram118_run (by decide +kernel)

def box12133_10_gram110 : Tree 12 := .split 11 0x3240421042a190819031b19893849381438140818031 4 8 (43485513874193) box12133_10_gram111 box12133_10_gram118
private theorem box12133_10_gram110_checked : box12133_10_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram109_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram110_run box12133_10_gram110_left_eq box12133_10_gram110_right_eq box12133_10_gram111_checked box12133_10_gram118_checked

private def box12133_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram109_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_10_gram119_run0 : Option (Grid 12) := box12133_10_gram119_run0Rows.map Grid.ofRows
private theorem box12133_10_gram119_run0_eq : (box12133_10_gram109_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_10_gram119_run0 := by decide +kernel

private theorem box12133_10_gram119_run : box12133_10_gram109_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_10_gram119_run0 :=
  box12133_10_gram119_run0_eq

private def box12133_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram119_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram119_left : Option (Grid 12) := box12133_10_gram119_leftRows.map Grid.ofRows
private theorem box12133_10_gram119_left_eq : splitChild? row12133Orientation.signs box12133_10_gram119_run0 0 0 4 8 (43485513874193) false = box12133_10_gram119_left := by decide +kernel

private def box12133_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram119_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram119_right : Option (Grid 12) := box12133_10_gram119_rightRows.map Grid.ofRows
private theorem box12133_10_gram119_right_eq : splitChild? row12133Orientation.signs box12133_10_gram119_run0 0 0 4 8 (43485513874193) true = box12133_10_gram119_right := by decide +kernel

private def box12133_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram119_left.bind (run row12133Orientation.signs 17 0x51a454b8b580b098509851839031b3985398b48193814031b1989384918443814081))).map Grid.toRows)
private def box12133_10_gram120_run0 : Option (Grid 12) := box12133_10_gram120_run0Rows.map Grid.ofRows
private theorem box12133_10_gram120_run0_eq : (box12133_10_gram119_left.bind (run row12133Orientation.signs 17 0x51a454b8b580b098509851839031b3985398b48193814031b1989384918443814081)) = box12133_10_gram120_run0 := by decide +kernel

private theorem box12133_10_gram120_run : box12133_10_gram119_left.bind (run row12133Orientation.signs 17 0x51a454b8b580b098509851839031b3985398b48193814031b1989384918443814081) = box12133_10_gram120_run0 :=
  box12133_10_gram120_run0_eq

private def box12133_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram120_run0 0 0 1 10 (58801836223723) false).map Grid.toRows)
private def box12133_10_gram120_left : Option (Grid 12) := box12133_10_gram120_leftRows.map Grid.ofRows
private theorem box12133_10_gram120_left_eq : splitChild? row12133Orientation.signs box12133_10_gram120_run0 0 0 1 10 (58801836223723) false = box12133_10_gram120_left := by decide +kernel

private def box12133_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram120_run0 0 0 1 10 (58801836223723) true).map Grid.toRows)
private def box12133_10_gram120_right : Option (Grid 12) := box12133_10_gram120_rightRows.map Grid.ofRows
private theorem box12133_10_gram120_right_eq : splitChild? row12133Orientation.signs box12133_10_gram120_run0 0 0 1 10 (58801836223723) true = box12133_10_gram120_right := by decide +kernel

private def box12133_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram120_left.bind (run row12133Orientation.signs 8 0xba85b5a1a25151a9ba85ba81a941a841))).map Grid.toRows)
private def box12133_10_gram121_run0 : Option (Grid 12) := box12133_10_gram121_run0Rows.map Grid.ofRows
private theorem box12133_10_gram121_run0_eq : (box12133_10_gram120_left.bind (run row12133Orientation.signs 8 0xba85b5a1a25151a9ba85ba81a941a841)) = box12133_10_gram121_run0 := by decide +kernel

private theorem box12133_10_gram121_run : box12133_10_gram120_left.bind (run row12133Orientation.signs 8 0xba85b5a1a25151a9ba85ba81a941a841) = box12133_10_gram121_run0 :=
  box12133_10_gram121_run0_eq

private def box12133_10_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram121_run0 0 0 1 8 (151834960079014) false).map Grid.toRows)
private def box12133_10_gram121_left : Option (Grid 12) := box12133_10_gram121_leftRows.map Grid.ofRows
private theorem box12133_10_gram121_left_eq : splitChild? row12133Orientation.signs box12133_10_gram121_run0 0 0 1 8 (151834960079014) false = box12133_10_gram121_left := by decide +kernel

private def box12133_10_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram121_run0 0 0 1 8 (151834960079014) true).map Grid.toRows)
private def box12133_10_gram121_right : Option (Grid 12) := box12133_10_gram121_rightRows.map Grid.ofRows
private theorem box12133_10_gram121_right_eq : splitChild? row12133Orientation.signs box12133_10_gram121_run0 0 0 1 8 (151834960079014) true = box12133_10_gram121_right := by decide +kernel

private def box12133_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram121_left.bind (run row12133Orientation.signs 25 0xb180813080b990b8b052b5a1b2a150a1ba81ba51a251a0412130321021ba51b8b198b098ba85b5a1ba8190814081a8418031))).map Grid.toRows)
private def box12133_10_gram122_run0 : Option (Grid 12) := box12133_10_gram122_run0Rows.map Grid.ofRows
private theorem box12133_10_gram122_run0_eq : (box12133_10_gram121_left.bind (run row12133Orientation.signs 25 0xb180813080b990b8b052b5a1b2a150a1ba81ba51a251a0412130321021ba51b8b198b098ba85b5a1ba8190814081a8418031)) = box12133_10_gram122_run0 := by decide +kernel

private theorem box12133_10_gram122_run : box12133_10_gram121_left.bind (run row12133Orientation.signs 25 0xb180813080b990b8b052b5a1b2a150a1ba81ba51a251a0412130321021ba51b8b198b098ba85b5a1ba8190814081a8418031) = box12133_10_gram122_run0 :=
  box12133_10_gram122_run0_eq

def box12133_10_gram122 : Tree 12 := .close 25 0xb180813080b990b8b052b5a1b2a150a1ba81ba51a251a0412130321021ba51b8b198b098ba85b5a1ba8190814081a8418031
private theorem box12133_10_gram122_checked : box12133_10_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram121_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram122_run (by decide +kernel)

private def box12133_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram121_right.bind (run row12133Orientation.signs 14 0xb052b5a1b2a150a1ba81ba51a251a04151b8b09890814081a8418031))).map Grid.toRows)
private def box12133_10_gram123_run0 : Option (Grid 12) := box12133_10_gram123_run0Rows.map Grid.ofRows
private theorem box12133_10_gram123_run0_eq : (box12133_10_gram121_right.bind (run row12133Orientation.signs 14 0xb052b5a1b2a150a1ba81ba51a251a04151b8b09890814081a8418031)) = box12133_10_gram123_run0 := by decide +kernel

private theorem box12133_10_gram123_run : box12133_10_gram121_right.bind (run row12133Orientation.signs 14 0xb052b5a1b2a150a1ba81ba51a251a04151b8b09890814081a8418031) = box12133_10_gram123_run0 :=
  box12133_10_gram123_run0_eq

def box12133_10_gram123 : Tree 12 := .close 14 0xb052b5a1b2a150a1ba81ba51a251a04151b8b09890814081a8418031
private theorem box12133_10_gram123_checked : box12133_10_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram121_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram123_run (by decide +kernel)

def box12133_10_gram121 : Tree 12 := .split 8 0xba85b5a1a25151a9ba85ba81a941a841 1 8 (151834960079014) box12133_10_gram122 box12133_10_gram123
private theorem box12133_10_gram121_checked : box12133_10_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram120_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram121_run box12133_10_gram121_left_eq box12133_10_gram121_right_eq box12133_10_gram122_checked box12133_10_gram123_checked

private def box12133_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram120_right.bind (run row12133Orientation.signs 31 0x312032b992b821b3824392a1a2514251b2312130321021ba92b842a1a2512130321021baba8554a1b2a1b581a251a89051a9a095ba85ba81a941a841a041))).map Grid.toRows)
private def box12133_10_gram124_run0 : Option (Grid 12) := box12133_10_gram124_run0Rows.map Grid.ofRows
private theorem box12133_10_gram124_run0_eq : (box12133_10_gram120_right.bind (run row12133Orientation.signs 31 0x312032b992b821b3824392a1a2514251b2312130321021ba92b842a1a2512130321021baba8554a1b2a1b581a251a89051a9a095ba85ba81a941a841a041)) = box12133_10_gram124_run0 := by decide +kernel

private theorem box12133_10_gram124_run : box12133_10_gram120_right.bind (run row12133Orientation.signs 31 0x312032b992b821b3824392a1a2514251b2312130321021ba92b842a1a2512130321021baba8554a1b2a1b581a251a89051a9a095ba85ba81a941a841a041) = box12133_10_gram124_run0 :=
  box12133_10_gram124_run0_eq

def box12133_10_gram124 : Tree 12 := .close 31 0x312032b992b821b3824392a1a2514251b2312130321021ba92b842a1a2512130321021baba8554a1b2a1b581a251a89051a9a095ba85ba81a941a841a041
private theorem box12133_10_gram124_checked : box12133_10_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram120_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram124_run (by decide +kernel)

def box12133_10_gram120 : Tree 12 := .split 17 0x51a454b8b580b098509851839031b3985398b48193814031b1989384918443814081 1 10 (58801836223723) box12133_10_gram121 box12133_10_gram124
private theorem box12133_10_gram120_checked : box12133_10_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram119_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram120_run box12133_10_gram120_left_eq box12133_10_gram120_right_eq box12133_10_gram121_checked box12133_10_gram124_checked

private def box12133_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram119_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841))).map Grid.toRows)
private def box12133_10_gram125_run0 : Option (Grid 12) := box12133_10_gram125_run0Rows.map Grid.ofRows
private theorem box12133_10_gram125_run0_eq : (box12133_10_gram119_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841)) = box12133_10_gram125_run0 := by decide +kernel

private theorem box12133_10_gram125_run : box12133_10_gram119_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841) = box12133_10_gram125_run0 :=
  box12133_10_gram125_run0_eq

private def box12133_10_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram125_run0 0 0 1 10 (58801836223723) false).map Grid.toRows)
private def box12133_10_gram125_left : Option (Grid 12) := box12133_10_gram125_leftRows.map Grid.ofRows
private theorem box12133_10_gram125_left_eq : splitChild? row12133Orientation.signs box12133_10_gram125_run0 0 0 1 10 (58801836223723) false = box12133_10_gram125_left := by decide +kernel

private def box12133_10_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram125_run0 0 0 1 10 (58801836223723) true).map Grid.toRows)
private def box12133_10_gram125_right : Option (Grid 12) := box12133_10_gram125_rightRows.map Grid.ofRows
private theorem box12133_10_gram125_right_eq : splitChild? row12133Orientation.signs box12133_10_gram125_run0 0 0 1 10 (58801836223723) true = box12133_10_gram125_right := by decide +kernel

private def box12133_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram125_left.bind (run row12133Orientation.signs 16 0x21a442b3a25142512130321021baba8554a1a25151a454b8b5a1ba41ba84a841))).map Grid.toRows)
private def box12133_10_gram126_run0 : Option (Grid 12) := box12133_10_gram126_run0Rows.map Grid.ofRows
private theorem box12133_10_gram126_run0_eq : (box12133_10_gram125_left.bind (run row12133Orientation.signs 16 0x21a442b3a25142512130321021baba8554a1a25151a454b8b5a1ba41ba84a841)) = box12133_10_gram126_run0 := by decide +kernel

private theorem box12133_10_gram126_run : box12133_10_gram125_left.bind (run row12133Orientation.signs 16 0x21a442b3a25142512130321021baba8554a1a25151a454b8b5a1ba41ba84a841) = box12133_10_gram126_run0 :=
  box12133_10_gram126_run0_eq

def box12133_10_gram126 : Tree 12 := .close 16 0x21a442b3a25142512130321021baba8554a1a25151a454b8b5a1ba41ba84a841
private theorem box12133_10_gram126_checked : box12133_10_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram125_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram126_run (by decide +kernel)

private def box12133_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram125_right.bind (run row12133Orientation.signs 15 0xb3212130321021bab19881a5ba85918551a4a25154b851a4b5a1ba41a841))).map Grid.toRows)
private def box12133_10_gram127_run0 : Option (Grid 12) := box12133_10_gram127_run0Rows.map Grid.ofRows
private theorem box12133_10_gram127_run0_eq : (box12133_10_gram125_right.bind (run row12133Orientation.signs 15 0xb3212130321021bab19881a5ba85918551a4a25154b851a4b5a1ba41a841)) = box12133_10_gram127_run0 := by decide +kernel

private theorem box12133_10_gram127_run : box12133_10_gram125_right.bind (run row12133Orientation.signs 15 0xb3212130321021bab19881a5ba85918551a4a25154b851a4b5a1ba41a841) = box12133_10_gram127_run0 :=
  box12133_10_gram127_run0_eq

def box12133_10_gram127 : Tree 12 := .close 15 0xb3212130321021bab19881a5ba85918551a4a25154b851a4b5a1ba41a841
private theorem box12133_10_gram127_checked : box12133_10_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram125_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram127_run (by decide +kernel)

def box12133_10_gram125 : Tree 12 := .split 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841 1 10 (58801836223723) box12133_10_gram126 box12133_10_gram127
private theorem box12133_10_gram125_checked : box12133_10_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram119_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram125_run box12133_10_gram125_left_eq box12133_10_gram125_right_eq box12133_10_gram126_checked box12133_10_gram127_checked

def box12133_10_gram119 : Tree 12 := .split 1 0x8031 4 8 (43485513874193) box12133_10_gram120 box12133_10_gram125
private theorem box12133_10_gram119_checked : box12133_10_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram109_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram119_run box12133_10_gram119_left_eq box12133_10_gram119_right_eq box12133_10_gram120_checked box12133_10_gram125_checked

def box12133_10_gram109 : Tree 12 := .split 0 0x0 1 8 (140631616471862) box12133_10_gram110 box12133_10_gram119
private theorem box12133_10_gram109_checked : box12133_10_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram85_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram109_run box12133_10_gram109_left_eq box12133_10_gram109_right_eq box12133_10_gram110_checked box12133_10_gram119_checked

def box12133_10_gram85 : Tree 12 := .split 1 0x9184 1 10 (47336463770565) box12133_10_gram86 box12133_10_gram109
theorem box12133_10_gram85_checked : box12133_10_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram84_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram85_run box12133_10_gram85_left_eq box12133_10_gram85_right_eq box12133_10_gram86_checked box12133_10_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
