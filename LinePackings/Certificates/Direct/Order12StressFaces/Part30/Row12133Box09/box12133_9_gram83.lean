module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram82_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_9_gram83_run0 : Option (Grid 12) := box12133_9_gram83_run0Rows.map Grid.ofRows
private theorem box12133_9_gram83_run0_eq : (box12133_9_gram82_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_9_gram83_run0 := by decide +kernel

private theorem box12133_9_gram83_run : box12133_9_gram82_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_9_gram83_run0 :=
  box12133_9_gram83_run0_eq

private def box12133_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram83_run0 0 0 1 10 (46338011280154) false).map Grid.toRows)
private def box12133_9_gram83_left : Option (Grid 12) := box12133_9_gram83_leftRows.map Grid.ofRows
private theorem box12133_9_gram83_left_eq : splitChild? row12133Orientation.signs box12133_9_gram83_run0 0 0 1 10 (46338011280154) false = box12133_9_gram83_left := by decide +kernel

private def box12133_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram83_run0 0 0 1 10 (46338011280154) true).map Grid.toRows)
private def box12133_9_gram83_right : Option (Grid 12) := box12133_9_gram83_rightRows.map Grid.ofRows
private theorem box12133_9_gram83_right_eq : splitChild? row12133Orientation.signs box12133_9_gram83_run0 0 0 1 10 (46338011280154) true = box12133_9_gram83_right := by decide +kernel

private theorem box12133_9_gram84_run : box12133_9_gram83_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram83_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram83_left

private def box12133_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram83_left 0 0 1 8 (140016987361936) false).map Grid.toRows)
private def box12133_9_gram84_left : Option (Grid 12) := box12133_9_gram84_leftRows.map Grid.ofRows
private theorem box12133_9_gram84_left_eq : splitChild? row12133Orientation.signs box12133_9_gram83_left 0 0 1 8 (140016987361936) false = box12133_9_gram84_left := by decide +kernel

private def box12133_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram83_left 0 0 1 8 (140016987361936) true).map Grid.toRows)
private def box12133_9_gram84_right : Option (Grid 12) := box12133_9_gram84_rightRows.map Grid.ofRows
private theorem box12133_9_gram84_right_eq : splitChild? row12133Orientation.signs box12133_9_gram83_left 0 0 1 8 (140016987361936) true = box12133_9_gram84_right := by decide +kernel

private def box12133_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram84_left.bind (run row12133Orientation.signs 17 0x3240421021303240421021303240421042a190819031938493814381408187318031))).map Grid.toRows)
private def box12133_9_gram85_run0 : Option (Grid 12) := box12133_9_gram85_run0Rows.map Grid.ofRows
private theorem box12133_9_gram85_run0_eq : (box12133_9_gram84_left.bind (run row12133Orientation.signs 17 0x3240421021303240421021303240421042a190819031938493814381408187318031)) = box12133_9_gram85_run0 := by decide +kernel

private theorem box12133_9_gram85_run : box12133_9_gram84_left.bind (run row12133Orientation.signs 17 0x3240421021303240421021303240421042a190819031938493814381408187318031) = box12133_9_gram85_run0 :=
  box12133_9_gram85_run0_eq

private def box12133_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram85_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram85_left : Option (Grid 12) := box12133_9_gram85_leftRows.map Grid.ofRows
private theorem box12133_9_gram85_left_eq : splitChild? row12133Orientation.signs box12133_9_gram85_run0 0 0 4 8 (42471301154685) false = box12133_9_gram85_left := by decide +kernel

private def box12133_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram85_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram85_right : Option (Grid 12) := box12133_9_gram85_rightRows.map Grid.ofRows
private theorem box12133_9_gram85_right_eq : splitChild? row12133Orientation.signs box12133_9_gram85_run0 0 0 4 8 (42471301154685) true = box12133_9_gram85_right := by decide +kernel

private def box12133_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram85_left.bind (run row12133Orientation.signs 30 0x824032404210213042b3324042102130324042102130324042102130324042102130b3989381b731b5803240b498b198b09893849184908443814081))).map Grid.toRows)
private def box12133_9_gram86_run0 : Option (Grid 12) := box12133_9_gram86_run0Rows.map Grid.ofRows
private theorem box12133_9_gram86_run0_eq : (box12133_9_gram85_left.bind (run row12133Orientation.signs 30 0x824032404210213042b3324042102130324042102130324042102130324042102130b3989381b731b5803240b498b198b09893849184908443814081)) = box12133_9_gram86_run0 := by decide +kernel

private theorem box12133_9_gram86_run : box12133_9_gram85_left.bind (run row12133Orientation.signs 30 0x824032404210213042b3324042102130324042102130324042102130324042102130b3989381b731b5803240b498b198b09893849184908443814081) = box12133_9_gram86_run0 :=
  box12133_9_gram86_run0_eq

private def box12133_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram86_run0 0 0 1 10 (34827709071034) false).map Grid.toRows)
private def box12133_9_gram86_left : Option (Grid 12) := box12133_9_gram86_leftRows.map Grid.ofRows
private theorem box12133_9_gram86_left_eq : splitChild? row12133Orientation.signs box12133_9_gram86_run0 0 0 1 10 (34827709071034) false = box12133_9_gram86_left := by decide +kernel

private def box12133_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram86_run0 0 0 1 10 (34827709071034) true).map Grid.toRows)
private def box12133_9_gram86_right : Option (Grid 12) := box12133_9_gram86_rightRows.map Grid.ofRows
private theorem box12133_9_gram86_right_eq : splitChild? row12133Orientation.signs box12133_9_gram86_run0 0 0 1 10 (34827709071034) true = box12133_9_gram86_right := by decide +kernel

private def box12133_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram86_left.bind (run row12133Orientation.signs 28 0x2180821021ba82a5a28582a1ba71a871a271213072b6a28587b3b7a1ba81a871b27182403240421072b687b3b7a1ba81ba41a841b2312130))).map Grid.toRows)
private def box12133_9_gram87_run0 : Option (Grid 12) := box12133_9_gram87_run0Rows.map Grid.ofRows
private theorem box12133_9_gram87_run0_eq : (box12133_9_gram86_left.bind (run row12133Orientation.signs 28 0x2180821021ba82a5a28582a1ba71a871a271213072b6a28587b3b7a1ba81a871b27182403240421072b687b3b7a1ba81ba41a841b2312130)) = box12133_9_gram87_run0 := by decide +kernel

private theorem box12133_9_gram87_run : box12133_9_gram86_left.bind (run row12133Orientation.signs 28 0x2180821021ba82a5a28582a1ba71a871a271213072b6a28587b3b7a1ba81a871b27182403240421072b687b3b7a1ba81ba41a841b2312130) = box12133_9_gram87_run0 :=
  box12133_9_gram87_run0_eq

def box12133_9_gram87 : Tree 12 := .close 28 0x2180821021ba82a5a28582a1ba71a871a271213072b6a28587b3b7a1ba81a871b27182403240421072b687b3b7a1ba81ba41a841b2312130
private theorem box12133_9_gram87_checked : box12133_9_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram86_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram87_run (by decide +kernel)

private def box12133_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram86_right.bind (run row12133Orientation.signs 20 0xb3212130321021b3b1a2ba71b731321021baa285b1a2b2a1ba7182404210ba85a285ba81a8412130))).map Grid.toRows)
private def box12133_9_gram88_run0 : Option (Grid 12) := box12133_9_gram88_run0Rows.map Grid.ofRows
private theorem box12133_9_gram88_run0_eq : (box12133_9_gram86_right.bind (run row12133Orientation.signs 20 0xb3212130321021b3b1a2ba71b731321021baa285b1a2b2a1ba7182404210ba85a285ba81a8412130)) = box12133_9_gram88_run0 := by decide +kernel

private theorem box12133_9_gram88_run : box12133_9_gram86_right.bind (run row12133Orientation.signs 20 0xb3212130321021b3b1a2ba71b731321021baa285b1a2b2a1ba7182404210ba85a285ba81a8412130) = box12133_9_gram88_run0 :=
  box12133_9_gram88_run0_eq

def box12133_9_gram88 : Tree 12 := .close 20 0xb3212130321021b3b1a2ba71b731321021baa285b1a2b2a1ba7182404210ba85a285ba81a8412130
private theorem box12133_9_gram88_checked : box12133_9_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram86_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram88_run (by decide +kernel)

def box12133_9_gram86 : Tree 12 := .split 30 0x824032404210213042b3324042102130324042102130324042102130324042102130b3989381b731b5803240b498b198b09893849184908443814081 1 10 (34827709071034) box12133_9_gram87 box12133_9_gram88
private theorem box12133_9_gram86_checked : box12133_9_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram85_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram86_run box12133_9_gram86_left_eq box12133_9_gram86_right_eq box12133_9_gram87_checked box12133_9_gram88_checked

private def box12133_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram85_right.bind (run row12133Orientation.signs 19 0xb3212130321021b3324021404320b384b18442b332404210b498b398b1989384438140812130))).map Grid.toRows)
private def box12133_9_gram89_run0 : Option (Grid 12) := box12133_9_gram89_run0Rows.map Grid.ofRows
private theorem box12133_9_gram89_run0_eq : (box12133_9_gram85_right.bind (run row12133Orientation.signs 19 0xb3212130321021b3324021404320b384b18442b332404210b498b398b1989384438140812130)) = box12133_9_gram89_run0 := by decide +kernel

private theorem box12133_9_gram89_run : box12133_9_gram85_right.bind (run row12133Orientation.signs 19 0xb3212130321021b3324021404320b384b18442b332404210b498b398b1989384438140812130) = box12133_9_gram89_run0 :=
  box12133_9_gram89_run0_eq

def box12133_9_gram89 : Tree 12 := .close 19 0xb3212130321021b3324021404320b384b18442b332404210b498b398b1989384438140812130
private theorem box12133_9_gram89_checked : box12133_9_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram85_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram89_run (by decide +kernel)

def box12133_9_gram85 : Tree 12 := .split 17 0x3240421021303240421021303240421042a190819031938493814381408187318031 4 8 (42471301154685) box12133_9_gram86 box12133_9_gram89
private theorem box12133_9_gram85_checked : box12133_9_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram84_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram85_run box12133_9_gram85_left_eq box12133_9_gram85_right_eq box12133_9_gram86_checked box12133_9_gram89_checked

private def box12133_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram84_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_9_gram90_run0 : Option (Grid 12) := box12133_9_gram90_run0Rows.map Grid.ofRows
private theorem box12133_9_gram90_run0_eq : (box12133_9_gram84_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_9_gram90_run0 := by decide +kernel

private theorem box12133_9_gram90_run : box12133_9_gram84_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_9_gram90_run0 :=
  box12133_9_gram90_run0_eq

private def box12133_9_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram90_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram90_left : Option (Grid 12) := box12133_9_gram90_leftRows.map Grid.ofRows
private theorem box12133_9_gram90_left_eq : splitChild? row12133Orientation.signs box12133_9_gram90_run0 0 0 4 8 (42471301154685) false = box12133_9_gram90_left := by decide +kernel

private def box12133_9_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram90_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram90_right : Option (Grid 12) := box12133_9_gram90_rightRows.map Grid.ofRows
private theorem box12133_9_gram90_right_eq : splitChild? row12133Orientation.signs box12133_9_gram90_run0 0 0 4 8 (42471301154685) true = box12133_9_gram90_right := by decide +kernel

private def box12133_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram90_left.bind (run row12133Orientation.signs 16 0x54b85183b580b0989031b3985398b4819381b7314031b498b198938491844381))).map Grid.toRows)
private def box12133_9_gram91_run0 : Option (Grid 12) := box12133_9_gram91_run0Rows.map Grid.ofRows
private theorem box12133_9_gram91_run0_eq : (box12133_9_gram90_left.bind (run row12133Orientation.signs 16 0x54b85183b580b0989031b3985398b4819381b7314031b498b198938491844381)) = box12133_9_gram91_run0 := by decide +kernel

private theorem box12133_9_gram91_run : box12133_9_gram90_left.bind (run row12133Orientation.signs 16 0x54b85183b580b0989031b3985398b4819381b7314031b498b198938491844381) = box12133_9_gram91_run0 :=
  box12133_9_gram91_run0_eq

private def box12133_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram91_run0 0 0 1 10 (34827709071034) false).map Grid.toRows)
private def box12133_9_gram91_left : Option (Grid 12) := box12133_9_gram91_leftRows.map Grid.ofRows
private theorem box12133_9_gram91_left_eq : splitChild? row12133Orientation.signs box12133_9_gram91_run0 0 0 1 10 (34827709071034) false = box12133_9_gram91_left := by decide +kernel

private def box12133_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram91_run0 0 0 1 10 (34827709071034) true).map Grid.toRows)
private def box12133_9_gram91_right : Option (Grid 12) := box12133_9_gram91_rightRows.map Grid.ofRows
private theorem box12133_9_gram91_right_eq : splitChild? row12133Orientation.signs box12133_9_gram91_run0 0 0 1 10 (34827709071034) true = box12133_9_gram91_right := by decide +kernel

private def box12133_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram91_left.bind (run row12133Orientation.signs 32 0x90b8b062607272b6b27172b6b27172b6b27172b6b27172b6b27172b670a1b27172b6a07370a1b27172b6a073a3b1b7a1b2a1ba7170b3b7a1ba81ba41a841a041))).map Grid.toRows)
private def box12133_9_gram92_run0 : Option (Grid 12) := box12133_9_gram92_run0Rows.map Grid.ofRows
private theorem box12133_9_gram92_run0_eq : (box12133_9_gram91_left.bind (run row12133Orientation.signs 32 0x90b8b062607272b6b27172b6b27172b6b27172b6b27172b6b27172b670a1b27172b6a07370a1b27172b6a073a3b1b7a1b2a1ba7170b3b7a1ba81ba41a841a041)) = box12133_9_gram92_run0 := by decide +kernel

private theorem box12133_9_gram92_run : box12133_9_gram91_left.bind (run row12133Orientation.signs 32 0x90b8b062607272b6b27172b6b27172b6b27172b6b27172b6b27172b670a1b27172b6a07370a1b27172b6a073a3b1b7a1b2a1ba7170b3b7a1ba81ba41a841a041) = box12133_9_gram92_run0 :=
  box12133_9_gram92_run0_eq

private def box12133_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram92_run0 0 0 1 8 (151261196502920) false).map Grid.toRows)
private def box12133_9_gram92_left : Option (Grid 12) := box12133_9_gram92_leftRows.map Grid.ofRows
private theorem box12133_9_gram92_left_eq : splitChild? row12133Orientation.signs box12133_9_gram92_run0 0 0 1 8 (151261196502920) false = box12133_9_gram92_left := by decide +kernel

private def box12133_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram92_run0 0 0 1 8 (151261196502920) true).map Grid.toRows)
private def box12133_9_gram92_right : Option (Grid 12) := box12133_9_gram92_rightRows.map Grid.ofRows
private theorem box12133_9_gram92_right_eq : splitChild? row12133Orientation.signs box12133_9_gram92_run0 0 0 1 8 (151261196502920) true = box12133_9_gram92_right := by decide +kernel

private def box12133_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram92_left.bind (run row12133Orientation.signs 10 0xb07670b3b7a1ba41b731b180b198b09890818031))).map Grid.toRows)
private def box12133_9_gram93_run0 : Option (Grid 12) := box12133_9_gram93_run0Rows.map Grid.ofRows
private theorem box12133_9_gram93_run0_eq : (box12133_9_gram92_left.bind (run row12133Orientation.signs 10 0xb07670b3b7a1ba41b731b180b198b09890818031)) = box12133_9_gram93_run0 := by decide +kernel

private theorem box12133_9_gram93_run : box12133_9_gram92_left.bind (run row12133Orientation.signs 10 0xb07670b3b7a1ba41b731b180b198b09890818031) = box12133_9_gram93_run0 :=
  box12133_9_gram93_run0_eq

def box12133_9_gram93 : Tree 12 := .close 10 0xb07670b3b7a1ba41b731b180b198b09890818031
private theorem box12133_9_gram93_checked : box12133_9_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram92_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram93_run (by decide +kernel)

private def box12133_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram92_right.bind (run row12133Orientation.signs 23 0xb062b231b031b18021303210b39821b7b7a66072b06270a19381ba71b271a041b7314031b180b198918443818031))).map Grid.toRows)
private def box12133_9_gram94_run0 : Option (Grid 12) := box12133_9_gram94_run0Rows.map Grid.ofRows
private theorem box12133_9_gram94_run0_eq : (box12133_9_gram92_right.bind (run row12133Orientation.signs 23 0xb062b231b031b18021303210b39821b7b7a66072b06270a19381ba71b271a041b7314031b180b198918443818031)) = box12133_9_gram94_run0 := by decide +kernel

private theorem box12133_9_gram94_run : box12133_9_gram92_right.bind (run row12133Orientation.signs 23 0xb062b231b031b18021303210b39821b7b7a66072b06270a19381ba71b271a041b7314031b180b198918443818031) = box12133_9_gram94_run0 :=
  box12133_9_gram94_run0_eq

def box12133_9_gram94 : Tree 12 := .close 23 0xb062b231b031b18021303210b39821b7b7a66072b06270a19381ba71b271a041b7314031b180b198918443818031
private theorem box12133_9_gram94_checked : box12133_9_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram92_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram94_run (by decide +kernel)

def box12133_9_gram92 : Tree 12 := .split 32 0x90b8b062607272b6b27172b6b27172b6b27172b6b27172b6b27172b670a1b27172b6a07370a1b27172b6a073a3b1b7a1b2a1ba7170b3b7a1ba81ba41a841a041 1 8 (151261196502920) box12133_9_gram93 box12133_9_gram94
private theorem box12133_9_gram92_checked : box12133_9_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram91_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram92_run box12133_9_gram92_left_eq box12133_9_gram92_right_eq box12133_9_gram93_checked box12133_9_gram94_checked

private def box12133_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram91_right.bind (run row12133Orientation.signs 21 0xba85b5a151a951a454b8b5a1ba8551a4b5a154b8ba85b5a151a454b8b5a1ba7151a4ba81ba41a941a841))).map Grid.toRows)
private def box12133_9_gram95_run0 : Option (Grid 12) := box12133_9_gram95_run0Rows.map Grid.ofRows
private theorem box12133_9_gram95_run0_eq : (box12133_9_gram91_right.bind (run row12133Orientation.signs 21 0xba85b5a151a951a454b8b5a1ba8551a4b5a154b8ba85b5a151a454b8b5a1ba7151a4ba81ba41a941a841)) = box12133_9_gram95_run0 := by decide +kernel

private theorem box12133_9_gram95_run : box12133_9_gram91_right.bind (run row12133Orientation.signs 21 0xba85b5a151a951a454b8b5a1ba8551a4b5a154b8ba85b5a151a454b8b5a1ba7151a4ba81ba41a941a841) = box12133_9_gram95_run0 :=
  box12133_9_gram95_run0_eq

private def box12133_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram95_run0 0 0 1 8 (151261196502920) false).map Grid.toRows)
private def box12133_9_gram95_left : Option (Grid 12) := box12133_9_gram95_leftRows.map Grid.ofRows
private theorem box12133_9_gram95_left_eq : splitChild? row12133Orientation.signs box12133_9_gram95_run0 0 0 1 8 (151261196502920) false = box12133_9_gram95_left := by decide +kernel

private def box12133_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram95_run0 0 0 1 8 (151261196502920) true).map Grid.toRows)
private def box12133_9_gram95_right : Option (Grid 12) := box12133_9_gram95_rightRows.map Grid.ofRows
private theorem box12133_9_gram95_right_eq : splitChild? row12133Orientation.signs box12133_9_gram95_run0 0 0 1 8 (151261196502920) true = box12133_9_gram95_right := by decide +kernel

private def box12133_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram95_left.bind (run row12133Orientation.signs 32 0x207670b360b2b062b7a1b2a1a271a2512130321060a9b098a6b721b772b6ba85b7a1b5a1b2a1ba71a251a041b731903151b8b198ba859384b5a1438190814081a8418031))).map Grid.toRows)
private def box12133_9_gram96_run0 : Option (Grid 12) := box12133_9_gram96_run0Rows.map Grid.ofRows
private theorem box12133_9_gram96_run0_eq : (box12133_9_gram95_left.bind (run row12133Orientation.signs 32 0x207670b360b2b062b7a1b2a1a271a2512130321060a9b098a6b721b772b6ba85b7a1b5a1b2a1ba71a251a041b731903151b8b198ba859384b5a1438190814081a8418031)) = box12133_9_gram96_run0 := by decide +kernel

private def box12133_9_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram96_run0.bind (run row12133Orientation.signs 2 0x207670b3))).map Grid.toRows)
private def box12133_9_gram96_run32 : Option (Grid 12) := box12133_9_gram96_run32Rows.map Grid.ofRows
private theorem box12133_9_gram96_run32_eq : (box12133_9_gram96_run0.bind (run row12133Orientation.signs 2 0x207670b3)) = box12133_9_gram96_run32 := by decide +kernel

private theorem box12133_9_gram96_run : box12133_9_gram95_left.bind (run row12133Orientation.signs 34 0x207670b360b2b062b7a1b2a1a271a2512130321060a9b098a6b721b772b6ba85b7a1b5a1b2a1ba71a251a041b731903151b8b198ba859384b5a1438190814081a8418031) = box12133_9_gram96_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x207670b360b2b062b7a1b2a1a271a2512130321060a9b098a6b721b772b6ba85b7a1b5a1b2a1ba71a251a041b731903151b8b198ba859384b5a1438190814081a8418031 box12133_9_gram96_run0_eq (box12133_9_gram96_run32_eq)

def box12133_9_gram96 : Tree 12 := .close 34 0x207670b360b2b062b7a1b2a1a271a2512130321060a9b098a6b721b772b6ba85b7a1b5a1b2a1ba71a251a041b731903151b8b198ba859384b5a1438190814081a8418031
private theorem box12133_9_gram96_checked : box12133_9_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram95_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram96_run (by decide +kernel)

private def box12133_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram95_right.bind (run row12133Orientation.signs 17 0x715275a12130321051a921b772b6b7a1b2a1ba71ba51a251a941b73151b8b1989184))).map Grid.toRows)
private def box12133_9_gram97_run0 : Option (Grid 12) := box12133_9_gram97_run0Rows.map Grid.ofRows
private theorem box12133_9_gram97_run0_eq : (box12133_9_gram95_right.bind (run row12133Orientation.signs 17 0x715275a12130321051a921b772b6b7a1b2a1ba71ba51a251a941b73151b8b1989184)) = box12133_9_gram97_run0 := by decide +kernel

private theorem box12133_9_gram97_run : box12133_9_gram95_right.bind (run row12133Orientation.signs 17 0x715275a12130321051a921b772b6b7a1b2a1ba71ba51a251a941b73151b8b1989184) = box12133_9_gram97_run0 :=
  box12133_9_gram97_run0_eq

def box12133_9_gram97 : Tree 12 := .close 17 0x715275a12130321051a921b772b6b7a1b2a1ba71ba51a251a941b73151b8b1989184
private theorem box12133_9_gram97_checked : box12133_9_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram95_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram97_run (by decide +kernel)

def box12133_9_gram95 : Tree 12 := .split 21 0xba85b5a151a951a454b8b5a1ba8551a4b5a154b8ba85b5a151a454b8b5a1ba7151a4ba81ba41a941a841 1 8 (151261196502920) box12133_9_gram96 box12133_9_gram97
private theorem box12133_9_gram95_checked : box12133_9_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram91_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram95_run box12133_9_gram95_left_eq box12133_9_gram95_right_eq box12133_9_gram96_checked box12133_9_gram97_checked

def box12133_9_gram91 : Tree 12 := .split 16 0x54b85183b580b0989031b3985398b4819381b7314031b498b198938491844381 1 10 (34827709071034) box12133_9_gram92 box12133_9_gram95
private theorem box12133_9_gram91_checked : box12133_9_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram90_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram91_run box12133_9_gram91_left_eq box12133_9_gram91_right_eq box12133_9_gram92_checked box12133_9_gram95_checked

private def box12133_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram90_right.bind (run row12133Orientation.signs 13 0xb731b580ba84b384b184b0845183b4985398b198938443814081))).map Grid.toRows)
private def box12133_9_gram98_run0 : Option (Grid 12) := box12133_9_gram98_run0Rows.map Grid.ofRows
private theorem box12133_9_gram98_run0_eq : (box12133_9_gram90_right.bind (run row12133Orientation.signs 13 0xb731b580ba84b384b184b0845183b4985398b198938443814081)) = box12133_9_gram98_run0 := by decide +kernel

private theorem box12133_9_gram98_run : box12133_9_gram90_right.bind (run row12133Orientation.signs 13 0xb731b580ba84b384b184b0845183b4985398b198938443814081) = box12133_9_gram98_run0 :=
  box12133_9_gram98_run0_eq

private def box12133_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram98_run0 0 0 1 10 (34827709071034) false).map Grid.toRows)
private def box12133_9_gram98_left : Option (Grid 12) := box12133_9_gram98_leftRows.map Grid.ofRows
private theorem box12133_9_gram98_left_eq : splitChild? row12133Orientation.signs box12133_9_gram98_run0 0 0 1 10 (34827709071034) false = box12133_9_gram98_left := by decide +kernel

private def box12133_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram98_run0 0 0 1 10 (34827709071034) true).map Grid.toRows)
private def box12133_9_gram98_right : Option (Grid 12) := box12133_9_gram98_rightRows.map Grid.ofRows
private theorem box12133_9_gram98_right_eq : splitChild? row12133Orientation.signs box12133_9_gram98_run0 0 0 1 10 (34827709071034) true = box12133_9_gram98_right := by decide +kernel

private def box12133_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram98_left.bind (run row12133Orientation.signs 32 0x5187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a871ba8587b3b7a1b5a1ba85a87187b35183b7a1b5a1ba85ba71a8715380ba8487b350a2b7a142a1ba41a841a041))).map Grid.toRows)
private def box12133_9_gram99_run0 : Option (Grid 12) := box12133_9_gram99_run0Rows.map Grid.ofRows
private theorem box12133_9_gram99_run0_eq : (box12133_9_gram98_left.bind (run row12133Orientation.signs 32 0x5187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a871ba8587b3b7a1b5a1ba85a87187b35183b7a1b5a1ba85ba71a8715380ba8487b350a2b7a142a1ba41a841a041)) = box12133_9_gram99_run0 := by decide +kernel

private def box12133_9_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram99_run0.bind (run row12133Orientation.signs 18 0x5187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1))).map Grid.toRows)
private def box12133_9_gram99_run32 : Option (Grid 12) := box12133_9_gram99_run32Rows.map Grid.ofRows
private theorem box12133_9_gram99_run32_eq : (box12133_9_gram99_run0.bind (run row12133Orientation.signs 18 0x5187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1)) = box12133_9_gram99_run32 := by decide +kernel

private theorem box12133_9_gram99_run : box12133_9_gram98_left.bind (run row12133Orientation.signs 50 0x5187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a871ba8587b3b7a1b5a1ba85a87187b35183b7a1b5a1ba85ba71a8715380ba8487b350a2b7a142a1ba41a841a041) = box12133_9_gram99_run32 :=
  run_from_eq row12133Orientation.signs 32 18 0x5187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a871ba8587b3b7a1b5a1ba85a87187b35183b7a1b5a1ba85ba71a8715380ba8487b350a2b7a142a1ba41a841a041 box12133_9_gram99_run0_eq (box12133_9_gram99_run32_eq)

private def box12133_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram99_run32 0 0 1 8 (151261196502920) false).map Grid.toRows)
private def box12133_9_gram99_left : Option (Grid 12) := box12133_9_gram99_leftRows.map Grid.ofRows
private theorem box12133_9_gram99_left_eq : splitChild? row12133Orientation.signs box12133_9_gram99_run32 0 0 1 8 (151261196502920) false = box12133_9_gram99_left := by decide +kernel

private def box12133_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram99_run32 0 0 1 8 (151261196502920) true).map Grid.toRows)
private def box12133_9_gram99_right : Option (Grid 12) := box12133_9_gram99_rightRows.map Grid.ofRows
private theorem box12133_9_gram99_right_eq : splitChild? row12133Orientation.signs box12133_9_gram99_run32 0 0 1 8 (151261196502920) true = box12133_9_gram99_right := by decide +kernel

private def box12133_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram99_left.bind (run row12133Orientation.signs 22 0xb076b084607363b2b2a1ba71a251b731324042105187ba85b384b1847183708387a143814081a871a8418031))).map Grid.toRows)
private def box12133_9_gram100_run0 : Option (Grid 12) := box12133_9_gram100_run0Rows.map Grid.ofRows
private theorem box12133_9_gram100_run0_eq : (box12133_9_gram99_left.bind (run row12133Orientation.signs 22 0xb076b084607363b2b2a1ba71a251b731324042105187ba85b384b1847183708387a143814081a871a8418031)) = box12133_9_gram100_run0 := by decide +kernel

private theorem box12133_9_gram100_run : box12133_9_gram99_left.bind (run row12133Orientation.signs 22 0xb076b084607363b2b2a1ba71a251b731324042105187ba85b384b1847183708387a143814081a871a8418031) = box12133_9_gram100_run0 :=
  box12133_9_gram100_run0_eq

def box12133_9_gram100 : Tree 12 := .close 22 0xb076b084607363b2b2a1ba71a251b731324042105187ba85b384b1847183708387a143814081a871a8418031
private theorem box12133_9_gram100_checked : box12133_9_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram99_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram100_run (by decide +kernel)

private def box12133_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram99_right.bind (run row12133Orientation.signs 32 0x7185517275a172a1a271a25121402130518772b642b35183b7a175a1b2a1ba71a251b731324042105398b1985187ba85b38493849184518387a1b5a175a143814081a871a8418031))).map Grid.toRows)
private def box12133_9_gram101_run0 : Option (Grid 12) := box12133_9_gram101_run0Rows.map Grid.ofRows
private theorem box12133_9_gram101_run0_eq : (box12133_9_gram99_right.bind (run row12133Orientation.signs 32 0x7185517275a172a1a271a25121402130518772b642b35183b7a175a1b2a1ba71a251b731324042105398b1985187ba85b38493849184518387a1b5a175a143814081a871a8418031)) = box12133_9_gram101_run0 := by decide +kernel

private def box12133_9_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram101_run0.bind (run row12133Orientation.signs 4 0x7185517275a172a1))).map Grid.toRows)
private def box12133_9_gram101_run32 : Option (Grid 12) := box12133_9_gram101_run32Rows.map Grid.ofRows
private theorem box12133_9_gram101_run32_eq : (box12133_9_gram101_run0.bind (run row12133Orientation.signs 4 0x7185517275a172a1)) = box12133_9_gram101_run32 := by decide +kernel

private theorem box12133_9_gram101_run : box12133_9_gram99_right.bind (run row12133Orientation.signs 36 0x7185517275a172a1a271a25121402130518772b642b35183b7a175a1b2a1ba71a251b731324042105398b1985187ba85b38493849184518387a1b5a175a143814081a871a8418031) = box12133_9_gram101_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x7185517275a172a1a271a25121402130518772b642b35183b7a175a1b2a1ba71a251b731324042105398b1985187ba85b38493849184518387a1b5a175a143814081a871a8418031 box12133_9_gram101_run0_eq (box12133_9_gram101_run32_eq)

def box12133_9_gram101 : Tree 12 := .close 36 0x7185517275a172a1a271a25121402130518772b642b35183b7a175a1b2a1ba71a251b731324042105398b1985187ba85b38493849184518387a1b5a175a143814081a871a8418031
private theorem box12133_9_gram101_checked : box12133_9_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram101_run (by decide +kernel)

def box12133_9_gram99 : Tree 12 := .split 50 0x5187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a8715187ba8587b3b7a1b5a175a1a871ba8587b3b7a1b5a1ba85a87187b35183b7a1b5a1ba85ba71a8715380ba8487b350a2b7a142a1ba41a841a041 1 8 (151261196502920) box12133_9_gram100 box12133_9_gram101
private theorem box12133_9_gram99_checked : box12133_9_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram98_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram99_run box12133_9_gram99_left_eq box12133_9_gram99_right_eq box12133_9_gram100_checked box12133_9_gram101_checked

private def box12133_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram98_right.bind (run row12133Orientation.signs 7 0xba8551a454b8ba7142a1ba81a841))).map Grid.toRows)
private def box12133_9_gram102_run0 : Option (Grid 12) := box12133_9_gram102_run0Rows.map Grid.ofRows
private theorem box12133_9_gram102_run0_eq : (box12133_9_gram98_right.bind (run row12133Orientation.signs 7 0xba8551a454b8ba7142a1ba81a841)) = box12133_9_gram102_run0 := by decide +kernel

private theorem box12133_9_gram102_run : box12133_9_gram98_right.bind (run row12133Orientation.signs 7 0xba8551a454b8ba7142a1ba81a841) = box12133_9_gram102_run0 :=
  box12133_9_gram102_run0_eq

private def box12133_9_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram102_run0 0 0 1 8 (151261196502920) false).map Grid.toRows)
private def box12133_9_gram102_left : Option (Grid 12) := box12133_9_gram102_leftRows.map Grid.ofRows
private theorem box12133_9_gram102_left_eq : splitChild? row12133Orientation.signs box12133_9_gram102_run0 0 0 1 8 (151261196502920) false = box12133_9_gram102_left := by decide +kernel

private def box12133_9_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram102_run0 0 0 1 8 (151261196502920) true).map Grid.toRows)
private def box12133_9_gram102_right : Option (Grid 12) := box12133_9_gram102_rightRows.map Grid.ofRows
private theorem box12133_9_gram102_right_eq : splitChild? row12133Orientation.signs box12133_9_gram102_run0 0 0 1 8 (151261196502920) true = box12133_9_gram102_right := by decide +kernel

private def box12133_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram102_left.bind (run row12133Orientation.signs 22 0xb062b2312140b1302130b07642b370b360b3b7a1b73132404210ba85b384b184b084b5a143814081a8418031))).map Grid.toRows)
private def box12133_9_gram103_run0 : Option (Grid 12) := box12133_9_gram103_run0Rows.map Grid.ofRows
private theorem box12133_9_gram103_run0_eq : (box12133_9_gram102_left.bind (run row12133Orientation.signs 22 0xb062b2312140b1302130b07642b370b360b3b7a1b73132404210ba85b384b184b084b5a143814081a8418031)) = box12133_9_gram103_run0 := by decide +kernel

private theorem box12133_9_gram103_run : box12133_9_gram102_left.bind (run row12133Orientation.signs 22 0xb062b2312140b1302130b07642b370b360b3b7a1b73132404210ba85b384b184b084b5a143814081a8418031) = box12133_9_gram103_run0 :=
  box12133_9_gram103_run0_eq

def box12133_9_gram103 : Tree 12 := .close 22 0xb062b2312140b1302130b07642b370b360b3b7a1b73132404210ba85b384b184b084b5a143814081a8418031
private theorem box12133_9_gram103_checked : box12133_9_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram102_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram103_run (by decide +kernel)

private def box12133_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram102_right.bind (run row12133Orientation.signs 25 0x715275a172b651a4b7a1b23132402140213054b8ba8542b35183b5a1ba71b73132404210b198b384b18443814081a8418031))).map Grid.toRows)
private def box12133_9_gram104_run0 : Option (Grid 12) := box12133_9_gram104_run0Rows.map Grid.ofRows
private theorem box12133_9_gram104_run0_eq : (box12133_9_gram102_right.bind (run row12133Orientation.signs 25 0x715275a172b651a4b7a1b23132402140213054b8ba8542b35183b5a1ba71b73132404210b198b384b18443814081a8418031)) = box12133_9_gram104_run0 := by decide +kernel

private theorem box12133_9_gram104_run : box12133_9_gram102_right.bind (run row12133Orientation.signs 25 0x715275a172b651a4b7a1b23132402140213054b8ba8542b35183b5a1ba71b73132404210b198b384b18443814081a8418031) = box12133_9_gram104_run0 :=
  box12133_9_gram104_run0_eq

def box12133_9_gram104 : Tree 12 := .close 25 0x715275a172b651a4b7a1b23132402140213054b8ba8542b35183b5a1ba71b73132404210b198b384b18443814081a8418031
private theorem box12133_9_gram104_checked : box12133_9_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram102_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram104_run (by decide +kernel)

def box12133_9_gram102 : Tree 12 := .split 7 0xba8551a454b8ba7142a1ba81a841 1 8 (151261196502920) box12133_9_gram103 box12133_9_gram104
private theorem box12133_9_gram102_checked : box12133_9_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram98_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram102_run box12133_9_gram102_left_eq box12133_9_gram102_right_eq box12133_9_gram103_checked box12133_9_gram104_checked

def box12133_9_gram98 : Tree 12 := .split 13 0xb731b580ba84b384b184b0845183b4985398b198938443814081 1 10 (34827709071034) box12133_9_gram99 box12133_9_gram102
private theorem box12133_9_gram98_checked : box12133_9_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram90_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram98_run box12133_9_gram98_left_eq box12133_9_gram98_right_eq box12133_9_gram99_checked box12133_9_gram102_checked

def box12133_9_gram90 : Tree 12 := .split 1 0x8031 4 8 (42471301154685) box12133_9_gram91 box12133_9_gram98
private theorem box12133_9_gram90_checked : box12133_9_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram84_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram90_run box12133_9_gram90_left_eq box12133_9_gram90_right_eq box12133_9_gram91_checked box12133_9_gram98_checked

def box12133_9_gram84 : Tree 12 := .split 0 0x0 1 8 (140016987361936) box12133_9_gram85 box12133_9_gram90
private theorem box12133_9_gram84_checked : box12133_9_gram84.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram83_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram84_run box12133_9_gram84_left_eq box12133_9_gram84_right_eq box12133_9_gram85_checked box12133_9_gram90_checked

private theorem box12133_9_gram105_run : box12133_9_gram83_right.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram83_right :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram83_right

private def box12133_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram83_right 0 0 1 8 (140016987361936) false).map Grid.toRows)
private def box12133_9_gram105_left : Option (Grid 12) := box12133_9_gram105_leftRows.map Grid.ofRows
private theorem box12133_9_gram105_left_eq : splitChild? row12133Orientation.signs box12133_9_gram83_right 0 0 1 8 (140016987361936) false = box12133_9_gram105_left := by decide +kernel

private def box12133_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram83_right 0 0 1 8 (140016987361936) true).map Grid.toRows)
private def box12133_9_gram105_right : Option (Grid 12) := box12133_9_gram105_rightRows.map Grid.ofRows
private theorem box12133_9_gram105_right_eq : splitChild? row12133Orientation.signs box12133_9_gram83_right 0 0 1 8 (140016987361936) true = box12133_9_gram105_right := by decide +kernel

private def box12133_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram105_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031))).map Grid.toRows)
private def box12133_9_gram106_run0 : Option (Grid 12) := box12133_9_gram106_run0Rows.map Grid.ofRows
private theorem box12133_9_gram106_run0_eq : (box12133_9_gram105_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031)) = box12133_9_gram106_run0 := by decide +kernel

private theorem box12133_9_gram106_run : box12133_9_gram105_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031) = box12133_9_gram106_run0 :=
  box12133_9_gram106_run0_eq

private def box12133_9_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram106_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram106_left : Option (Grid 12) := box12133_9_gram106_leftRows.map Grid.ofRows
private theorem box12133_9_gram106_left_eq : splitChild? row12133Orientation.signs box12133_9_gram106_run0 0 0 4 8 (42471301154685) false = box12133_9_gram106_left := by decide +kernel

private def box12133_9_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram106_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram106_right : Option (Grid 12) := box12133_9_gram106_rightRows.map Grid.ofRows
private theorem box12133_9_gram106_right_eq : splitChild? row12133Orientation.signs box12133_9_gram106_run0 0 0 4 8 (42471301154685) true = box12133_9_gram106_right := by decide +kernel

private def box12133_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram106_left.bind (run row12133Orientation.signs 18 0x3240421051a442a154b8b731b580b498b398b198b098938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_9_gram107_run0 : Option (Grid 12) := box12133_9_gram107_run0Rows.map Grid.ofRows
private theorem box12133_9_gram107_run0_eq : (box12133_9_gram106_left.bind (run row12133Orientation.signs 18 0x3240421051a442a154b8b731b580b498b398b198b098938491849084ba8143814081a841)) = box12133_9_gram107_run0 := by decide +kernel

private theorem box12133_9_gram107_run : box12133_9_gram106_left.bind (run row12133Orientation.signs 18 0x3240421051a442a154b8b731b580b498b398b198b098938491849084ba8143814081a841) = box12133_9_gram107_run0 :=
  box12133_9_gram107_run0_eq

private def box12133_9_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram107_run0 0 0 1 10 (57848313489274) false).map Grid.toRows)
private def box12133_9_gram107_left : Option (Grid 12) := box12133_9_gram107_leftRows.map Grid.ofRows
private theorem box12133_9_gram107_left_eq : splitChild? row12133Orientation.signs box12133_9_gram107_run0 0 0 1 10 (57848313489274) false = box12133_9_gram107_left := by decide +kernel

private def box12133_9_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram107_run0 0 0 1 10 (57848313489274) true).map Grid.toRows)
private def box12133_9_gram107_right : Option (Grid 12) := box12133_9_gram107_rightRows.map Grid.ofRows
private theorem box12133_9_gram107_right_eq : splitChild? row12133Orientation.signs box12133_9_gram107_run0 0 0 1 10 (57848313489274) true = box12133_9_gram107_right := by decide +kernel

private def box12133_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram107_left.bind (run row12133Orientation.signs 32 0xb3212130321021b3b1a22130321021baba85a285b5a1ba71b7318240421051b8b1a22130a28582403240421042b321303240421042b8b2a12130a285824382403240421042a1213032404210ba8542a1ba71a8412130))).map Grid.toRows)
private def box12133_9_gram108_run0 : Option (Grid 12) := box12133_9_gram108_run0Rows.map Grid.ofRows
private theorem box12133_9_gram108_run0_eq : (box12133_9_gram107_left.bind (run row12133Orientation.signs 32 0xb3212130321021b3b1a22130321021baba85a285b5a1ba71b7318240421051b8b1a22130a28582403240421042b321303240421042b8b2a12130a285824382403240421042a1213032404210ba8542a1ba71a8412130)) = box12133_9_gram108_run0 := by decide +kernel

private def box12133_9_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram108_run0.bind (run row12133Orientation.signs 11 0xb3212130321021b3b1a22130321021baba85a285b5a1))).map Grid.toRows)
private def box12133_9_gram108_run32 : Option (Grid 12) := box12133_9_gram108_run32Rows.map Grid.ofRows
private theorem box12133_9_gram108_run32_eq : (box12133_9_gram108_run0.bind (run row12133Orientation.signs 11 0xb3212130321021b3b1a22130321021baba85a285b5a1)) = box12133_9_gram108_run32 := by decide +kernel

private theorem box12133_9_gram108_run : box12133_9_gram107_left.bind (run row12133Orientation.signs 43 0xb3212130321021b3b1a22130321021baba85a285b5a1ba71b7318240421051b8b1a22130a28582403240421042b321303240421042b8b2a12130a285824382403240421042a1213032404210ba8542a1ba71a8412130) = box12133_9_gram108_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0xb3212130321021b3b1a22130321021baba85a285b5a1ba71b7318240421051b8b1a22130a28582403240421042b321303240421042b8b2a12130a285824382403240421042a1213032404210ba8542a1ba71a8412130 box12133_9_gram108_run0_eq (box12133_9_gram108_run32_eq)

def box12133_9_gram108 : Tree 12 := .close 43 0xb3212130321021b3b1a22130321021baba85a285b5a1ba71b7318240421051b8b1a22130a28582403240421042b321303240421042b8b2a12130a285824382403240421042a1213032404210ba8542a1ba71a8412130
private theorem box12133_9_gram108_checked : box12133_9_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram107_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram108_run (by decide +kernel)

private def box12133_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram107_right.bind (run row12133Orientation.signs 8 0x324042a12130324051a442a1a941a041))).map Grid.toRows)
private def box12133_9_gram109_run0 : Option (Grid 12) := box12133_9_gram109_run0Rows.map Grid.ofRows
private theorem box12133_9_gram109_run0_eq : (box12133_9_gram107_right.bind (run row12133Orientation.signs 8 0x324042a12130324051a442a1a941a041)) = box12133_9_gram109_run0 := by decide +kernel

private theorem box12133_9_gram109_run : box12133_9_gram107_right.bind (run row12133Orientation.signs 8 0x324042a12130324051a442a1a941a041) = box12133_9_gram109_run0 :=
  box12133_9_gram109_run0_eq

private def box12133_9_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram109_run0 0 0 1 8 (128772778220952) false).map Grid.toRows)
private def box12133_9_gram109_left : Option (Grid 12) := box12133_9_gram109_leftRows.map Grid.ofRows
private theorem box12133_9_gram109_left_eq : splitChild? row12133Orientation.signs box12133_9_gram109_run0 0 0 1 8 (128772778220952) false = box12133_9_gram109_left := by decide +kernel

private def box12133_9_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram109_run0 0 0 1 8 (128772778220952) true).map Grid.toRows)
private def box12133_9_gram109_right : Option (Grid 12) := box12133_9_gram109_rightRows.map Grid.ofRows
private theorem box12133_9_gram109_right_eq : splitChild? row12133Orientation.signs box12133_9_gram109_run0 0 0 1 8 (128772778220952) true = box12133_9_gram109_right := by decide +kernel

private def box12133_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram109_left.bind (run row12133Orientation.signs 16 0xb3212130321021baba85a285b5a1ba818240421051b8b198ba854081a8418031))).map Grid.toRows)
private def box12133_9_gram110_run0 : Option (Grid 12) := box12133_9_gram110_run0Rows.map Grid.ofRows
private theorem box12133_9_gram110_run0_eq : (box12133_9_gram109_left.bind (run row12133Orientation.signs 16 0xb3212130321021baba85a285b5a1ba818240421051b8b198ba854081a8418031)) = box12133_9_gram110_run0 := by decide +kernel

private theorem box12133_9_gram110_run : box12133_9_gram109_left.bind (run row12133Orientation.signs 16 0xb3212130321021baba85a285b5a1ba818240421051b8b198ba854081a8418031) = box12133_9_gram110_run0 :=
  box12133_9_gram110_run0_eq

def box12133_9_gram110 : Tree 12 := .close 16 0xb3212130321021baba85a285b5a1ba818240421051b8b198ba854081a8418031
private theorem box12133_9_gram110_checked : box12133_9_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram109_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram110_run (by decide +kernel)

private def box12133_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram109_right.bind (run row12133Orientation.signs 32 0xb2a1ba71a251b731ba21b321a2b0b1802130321021ba51a9ba85b052b5a1b2a1ba81a251a941a041a89051a950a951b8b198b0985098ba8591849084a08190814081a84180312130))).map Grid.toRows)
private def box12133_9_gram111_run0 : Option (Grid 12) := box12133_9_gram111_run0Rows.map Grid.ofRows
private theorem box12133_9_gram111_run0_eq : (box12133_9_gram109_right.bind (run row12133Orientation.signs 32 0xb2a1ba71a251b731ba21b321a2b0b1802130321021ba51a9ba85b052b5a1b2a1ba81a251a941a041a89051a950a951b8b198b0985098ba8591849084a08190814081a84180312130)) = box12133_9_gram111_run0 := by decide +kernel

private def box12133_9_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram111_run0.bind (run row12133Orientation.signs 4 0xb2a1ba71a251b731))).map Grid.toRows)
private def box12133_9_gram111_run32 : Option (Grid 12) := box12133_9_gram111_run32Rows.map Grid.ofRows
private theorem box12133_9_gram111_run32_eq : (box12133_9_gram111_run0.bind (run row12133Orientation.signs 4 0xb2a1ba71a251b731)) = box12133_9_gram111_run32 := by decide +kernel

private theorem box12133_9_gram111_run : box12133_9_gram109_right.bind (run row12133Orientation.signs 36 0xb2a1ba71a251b731ba21b321a2b0b1802130321021ba51a9ba85b052b5a1b2a1ba81a251a941a041a89051a950a951b8b198b0985098ba8591849084a08190814081a84180312130) = box12133_9_gram111_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xb2a1ba71a251b731ba21b321a2b0b1802130321021ba51a9ba85b052b5a1b2a1ba81a251a941a041a89051a950a951b8b198b0985098ba8591849084a08190814081a84180312130 box12133_9_gram111_run0_eq (box12133_9_gram111_run32_eq)

def box12133_9_gram111 : Tree 12 := .close 36 0xb2a1ba71a251b731ba21b321a2b0b1802130321021ba51a9ba85b052b5a1b2a1ba81a251a941a041a89051a950a951b8b198b0985098ba8591849084a08190814081a84180312130
private theorem box12133_9_gram111_checked : box12133_9_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram109_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram111_run (by decide +kernel)

def box12133_9_gram109 : Tree 12 := .split 8 0x324042a12130324051a442a1a941a041 1 8 (128772778220952) box12133_9_gram110 box12133_9_gram111
private theorem box12133_9_gram109_checked : box12133_9_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram107_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram109_run box12133_9_gram109_left_eq box12133_9_gram109_right_eq box12133_9_gram110_checked box12133_9_gram111_checked

def box12133_9_gram107 : Tree 12 := .split 18 0x3240421051a442a154b8b731b580b498b398b198b098938491849084ba8143814081a841 1 10 (57848313489274) box12133_9_gram108 box12133_9_gram109
private theorem box12133_9_gram107_checked : box12133_9_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram106_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram107_run box12133_9_gram107_left_eq box12133_9_gram107_right_eq box12133_9_gram108_checked box12133_9_gram109_checked

private def box12133_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram106_right.bind (run row12133Orientation.signs 28 0xb0626032b2313240b130213040b842a5b08440b3b0623240421054b860b3b24342a1b5802130b384b184b08432404210b49842a143814081))).map Grid.toRows)
private def box12133_9_gram112_run0 : Option (Grid 12) := box12133_9_gram112_run0Rows.map Grid.ofRows
private theorem box12133_9_gram112_run0_eq : (box12133_9_gram106_right.bind (run row12133Orientation.signs 28 0xb0626032b2313240b130213040b842a5b08440b3b0623240421054b860b3b24342a1b5802130b384b184b08432404210b49842a143814081)) = box12133_9_gram112_run0 := by decide +kernel

private theorem box12133_9_gram112_run : box12133_9_gram106_right.bind (run row12133Orientation.signs 28 0xb0626032b2313240b130213040b842a5b08440b3b0623240421054b860b3b24342a1b5802130b384b184b08432404210b49842a143814081) = box12133_9_gram112_run0 :=
  box12133_9_gram112_run0_eq

def box12133_9_gram112 : Tree 12 := .close 28 0xb0626032b2313240b130213040b842a5b08440b3b0623240421054b860b3b24342a1b5802130b384b184b08432404210b49842a143814081
private theorem box12133_9_gram112_checked : box12133_9_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram106_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram112_run (by decide +kernel)

def box12133_9_gram106 : Tree 12 := .split 7 0x90819031b1989384938143818031 4 8 (42471301154685) box12133_9_gram107 box12133_9_gram112
private theorem box12133_9_gram106_checked : box12133_9_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram105_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram106_run box12133_9_gram106_left_eq box12133_9_gram106_right_eq box12133_9_gram107_checked box12133_9_gram112_checked

private def box12133_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram105_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_9_gram113_run0 : Option (Grid 12) := box12133_9_gram113_run0Rows.map Grid.ofRows
private theorem box12133_9_gram113_run0_eq : (box12133_9_gram105_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_9_gram113_run0 := by decide +kernel

private theorem box12133_9_gram113_run : box12133_9_gram105_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_9_gram113_run0 :=
  box12133_9_gram113_run0_eq

private def box12133_9_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram113_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram113_left : Option (Grid 12) := box12133_9_gram113_leftRows.map Grid.ofRows
private theorem box12133_9_gram113_left_eq : splitChild? row12133Orientation.signs box12133_9_gram113_run0 0 0 4 8 (42471301154685) false = box12133_9_gram113_left := by decide +kernel

private def box12133_9_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram113_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram113_right : Option (Grid 12) := box12133_9_gram113_rightRows.map Grid.ofRows
private theorem box12133_9_gram113_right_eq : splitChild? row12133Orientation.signs box12133_9_gram113_run0 0 0 4 8 (42471301154685) true = box12133_9_gram113_right := by decide +kernel

private def box12133_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram113_left.bind (run row12133Orientation.signs 20 0x51a951a454b8ba85b580b0985098518390315398b4819381a9414031b1989384918443814081a841))).map Grid.toRows)
private def box12133_9_gram114_run0 : Option (Grid 12) := box12133_9_gram114_run0Rows.map Grid.ofRows
private theorem box12133_9_gram114_run0_eq : (box12133_9_gram113_left.bind (run row12133Orientation.signs 20 0x51a951a454b8ba85b580b0985098518390315398b4819381a9414031b1989384918443814081a841)) = box12133_9_gram114_run0 := by decide +kernel

private theorem box12133_9_gram114_run : box12133_9_gram113_left.bind (run row12133Orientation.signs 20 0x51a951a454b8ba85b580b0985098518390315398b4819381a9414031b1989384918443814081a841) = box12133_9_gram114_run0 :=
  box12133_9_gram114_run0_eq

private def box12133_9_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram114_run0 0 0 1 10 (57848313489274) false).map Grid.toRows)
private def box12133_9_gram114_left : Option (Grid 12) := box12133_9_gram114_leftRows.map Grid.ofRows
private theorem box12133_9_gram114_left_eq : splitChild? row12133Orientation.signs box12133_9_gram114_run0 0 0 1 10 (57848313489274) false = box12133_9_gram114_left := by decide +kernel

private def box12133_9_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram114_run0 0 0 1 10 (57848313489274) true).map Grid.toRows)
private def box12133_9_gram114_right : Option (Grid 12) := box12133_9_gram114_rightRows.map Grid.ofRows
private theorem box12133_9_gram114_right_eq : splitChild? row12133Orientation.signs box12133_9_gram114_run0 0 0 1 10 (57848313489274) true = box12133_9_gram114_right := by decide +kernel

private def box12133_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram114_left.bind (run row12133Orientation.signs 3 0xa25151a9a941))).map Grid.toRows)
private def box12133_9_gram115_run0 : Option (Grid 12) := box12133_9_gram115_run0Rows.map Grid.ofRows
private theorem box12133_9_gram115_run0_eq : (box12133_9_gram114_left.bind (run row12133Orientation.signs 3 0xa25151a9a941)) = box12133_9_gram115_run0 := by decide +kernel

private theorem box12133_9_gram115_run : box12133_9_gram114_left.bind (run row12133Orientation.signs 3 0xa25151a9a941) = box12133_9_gram115_run0 :=
  box12133_9_gram115_run0_eq

private def box12133_9_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram115_run0 0 0 1 8 (151261196502920) false).map Grid.toRows)
private def box12133_9_gram115_left : Option (Grid 12) := box12133_9_gram115_leftRows.map Grid.ofRows
private theorem box12133_9_gram115_left_eq : splitChild? row12133Orientation.signs box12133_9_gram115_run0 0 0 1 8 (151261196502920) false = box12133_9_gram115_left := by decide +kernel

private def box12133_9_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram115_run0 0 0 1 8 (151261196502920) true).map Grid.toRows)
private def box12133_9_gram115_right : Option (Grid 12) := box12133_9_gram115_rightRows.map Grid.ofRows
private theorem box12133_9_gram115_right_eq : splitChild? row12133Orientation.signs box12133_9_gram115_run0 0 0 1 8 (151261196502920) true = box12133_9_gram115_right := by decide +kernel

private def box12133_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram115_left.bind (run row12133Orientation.signs 21 0xb052b5a1b2a150a1ba81ba51a251a0412130321021ba51b8b198b098ba85b5a1ba8190814081a8418031))).map Grid.toRows)
private def box12133_9_gram116_run0 : Option (Grid 12) := box12133_9_gram116_run0Rows.map Grid.ofRows
private theorem box12133_9_gram116_run0_eq : (box12133_9_gram115_left.bind (run row12133Orientation.signs 21 0xb052b5a1b2a150a1ba81ba51a251a0412130321021ba51b8b198b098ba85b5a1ba8190814081a8418031)) = box12133_9_gram116_run0 := by decide +kernel

private theorem box12133_9_gram116_run : box12133_9_gram115_left.bind (run row12133Orientation.signs 21 0xb052b5a1b2a150a1ba81ba51a251a0412130321021ba51b8b198b098ba85b5a1ba8190814081a8418031) = box12133_9_gram116_run0 :=
  box12133_9_gram116_run0_eq

def box12133_9_gram116 : Tree 12 := .close 21 0xb052b5a1b2a150a1ba81ba51a251a0412130321021ba51b8b198b098ba85b5a1ba8190814081a8418031
private theorem box12133_9_gram116_checked : box12133_9_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram115_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram116_run (by decide +kernel)

private def box12133_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram115_right.bind (run row12133Orientation.signs 14 0xa2b1ba81ba51a2512130321021ba51b8b198ba859184ba81b581a841))).map Grid.toRows)
private def box12133_9_gram117_run0 : Option (Grid 12) := box12133_9_gram117_run0Rows.map Grid.ofRows
private theorem box12133_9_gram117_run0_eq : (box12133_9_gram115_right.bind (run row12133Orientation.signs 14 0xa2b1ba81ba51a2512130321021ba51b8b198ba859184ba81b581a841)) = box12133_9_gram117_run0 := by decide +kernel

private theorem box12133_9_gram117_run : box12133_9_gram115_right.bind (run row12133Orientation.signs 14 0xa2b1ba81ba51a2512130321021ba51b8b198ba859184ba81b581a841) = box12133_9_gram117_run0 :=
  box12133_9_gram117_run0_eq

def box12133_9_gram117 : Tree 12 := .close 14 0xa2b1ba81ba51a2512130321021ba51b8b198ba859184ba81b581a841
private theorem box12133_9_gram117_checked : box12133_9_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram115_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram117_run (by decide +kernel)

def box12133_9_gram115 : Tree 12 := .split 3 0xa25151a9a941 1 8 (151261196502920) box12133_9_gram116 box12133_9_gram117
private theorem box12133_9_gram115_checked : box12133_9_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram114_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram115_run box12133_9_gram115_left_eq box12133_9_gram115_right_eq box12133_9_gram116_checked box12133_9_gram117_checked

private def box12133_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram114_right.bind (run row12133Orientation.signs 28 0x9380931080b990b8b052b2a1a2512130321021ba50a990b8ba85b052b2a1b581ba51a251a89051a950a9a095ba85b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_9_gram118_run0 : Option (Grid 12) := box12133_9_gram118_run0Rows.map Grid.ofRows
private theorem box12133_9_gram118_run0_eq : (box12133_9_gram114_right.bind (run row12133Orientation.signs 28 0x9380931080b990b8b052b2a1a2512130321021ba50a990b8ba85b052b2a1b581ba51a251a89051a950a9a095ba85b5a1ba81a941a841a041)) = box12133_9_gram118_run0 := by decide +kernel

private theorem box12133_9_gram118_run : box12133_9_gram114_right.bind (run row12133Orientation.signs 28 0x9380931080b990b8b052b2a1a2512130321021ba50a990b8ba85b052b2a1b581ba51a251a89051a950a9a095ba85b5a1ba81a941a841a041) = box12133_9_gram118_run0 :=
  box12133_9_gram118_run0_eq

def box12133_9_gram118 : Tree 12 := .close 28 0x9380931080b990b8b052b2a1a2512130321021ba50a990b8ba85b052b2a1b581ba51a251a89051a950a9a095ba85b5a1ba81a941a841a041
private theorem box12133_9_gram118_checked : box12133_9_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram114_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram118_run (by decide +kernel)

def box12133_9_gram114 : Tree 12 := .split 20 0x51a951a454b8ba85b580b0985098518390315398b4819381a9414031b1989384918443814081a841 1 10 (57848313489274) box12133_9_gram115 box12133_9_gram118
private theorem box12133_9_gram114_checked : box12133_9_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram113_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram114_run box12133_9_gram114_left_eq box12133_9_gram114_right_eq box12133_9_gram115_checked box12133_9_gram118_checked

private def box12133_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram113_right.bind (run row12133Orientation.signs 15 0x51a454b8ba85b580ba84b184b0845183b4985398b198938443814081a841))).map Grid.toRows)
private def box12133_9_gram119_run0 : Option (Grid 12) := box12133_9_gram119_run0Rows.map Grid.ofRows
private theorem box12133_9_gram119_run0_eq : (box12133_9_gram113_right.bind (run row12133Orientation.signs 15 0x51a454b8ba85b580ba84b184b0845183b4985398b198938443814081a841)) = box12133_9_gram119_run0 := by decide +kernel

private theorem box12133_9_gram119_run : box12133_9_gram113_right.bind (run row12133Orientation.signs 15 0x51a454b8ba85b580ba84b184b0845183b4985398b198938443814081a841) = box12133_9_gram119_run0 :=
  box12133_9_gram119_run0_eq

private def box12133_9_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram119_run0 0 0 1 10 (57848313489274) false).map Grid.toRows)
private def box12133_9_gram119_left : Option (Grid 12) := box12133_9_gram119_leftRows.map Grid.ofRows
private theorem box12133_9_gram119_left_eq : splitChild? row12133Orientation.signs box12133_9_gram119_run0 0 0 1 10 (57848313489274) false = box12133_9_gram119_left := by decide +kernel

private def box12133_9_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram119_run0 0 0 1 10 (57848313489274) true).map Grid.toRows)
private def box12133_9_gram119_right : Option (Grid 12) := box12133_9_gram119_rightRows.map Grid.ofRows
private theorem box12133_9_gram119_right_eq : splitChild? row12133Orientation.signs box12133_9_gram119_run0 0 0 1 10 (57848313489274) true = box12133_9_gram119_right := by decide +kernel

private def box12133_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram119_left.bind (run row12133Orientation.signs 21 0x715272a12130321021ba72b6b7a6ba85b5a175a1b2a1a25151a4b7a154b8ba85b5a1ba41ba85ba84a841))).map Grid.toRows)
private def box12133_9_gram120_run0 : Option (Grid 12) := box12133_9_gram120_run0Rows.map Grid.ofRows
private theorem box12133_9_gram120_run0_eq : (box12133_9_gram119_left.bind (run row12133Orientation.signs 21 0x715272a12130321021ba72b6b7a6ba85b5a175a1b2a1a25151a4b7a154b8ba85b5a1ba41ba85ba84a841)) = box12133_9_gram120_run0 := by decide +kernel

private theorem box12133_9_gram120_run : box12133_9_gram119_left.bind (run row12133Orientation.signs 21 0x715272a12130321021ba72b6b7a6ba85b5a175a1b2a1a25151a4b7a154b8ba85b5a1ba41ba85ba84a841) = box12133_9_gram120_run0 :=
  box12133_9_gram120_run0_eq

def box12133_9_gram120 : Tree 12 := .close 21 0x715272a12130321021ba72b6b7a6ba85b5a175a1b2a1a25151a4b7a154b8ba85b5a1ba41ba85ba84a841
private theorem box12133_9_gram120_checked : box12133_9_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram119_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram120_run (by decide +kernel)

private def box12133_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram119_right.bind (run row12133Orientation.signs 5 0x108551a454b8b5a1ba41))).map Grid.toRows)
private def box12133_9_gram121_run0 : Option (Grid 12) := box12133_9_gram121_run0Rows.map Grid.ofRows
private theorem box12133_9_gram121_run0_eq : (box12133_9_gram119_right.bind (run row12133Orientation.signs 5 0x108551a454b8b5a1ba41)) = box12133_9_gram121_run0 := by decide +kernel

private theorem box12133_9_gram121_run : box12133_9_gram119_right.bind (run row12133Orientation.signs 5 0x108551a454b8b5a1ba41) = box12133_9_gram121_run0 :=
  box12133_9_gram121_run0_eq

def box12133_9_gram121 : Tree 12 := .close 5 0x108551a454b8b5a1ba41
private theorem box12133_9_gram121_checked : box12133_9_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram119_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram121_run (by decide +kernel)

def box12133_9_gram119 : Tree 12 := .split 15 0x51a454b8ba85b580ba84b184b0845183b4985398b198938443814081a841 1 10 (57848313489274) box12133_9_gram120 box12133_9_gram121
private theorem box12133_9_gram119_checked : box12133_9_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram113_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram119_run box12133_9_gram119_left_eq box12133_9_gram119_right_eq box12133_9_gram120_checked box12133_9_gram121_checked

def box12133_9_gram113 : Tree 12 := .split 1 0x8031 4 8 (42471301154685) box12133_9_gram114 box12133_9_gram119
private theorem box12133_9_gram113_checked : box12133_9_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram105_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram113_run box12133_9_gram113_left_eq box12133_9_gram113_right_eq box12133_9_gram114_checked box12133_9_gram119_checked

def box12133_9_gram105 : Tree 12 := .split 0 0x0 1 8 (140016987361936) box12133_9_gram106 box12133_9_gram113
private theorem box12133_9_gram105_checked : box12133_9_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram83_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram105_run box12133_9_gram105_left_eq box12133_9_gram105_right_eq box12133_9_gram106_checked box12133_9_gram113_checked

def box12133_9_gram83 : Tree 12 := .split 1 0x9184 1 10 (46338011280154) box12133_9_gram84 box12133_9_gram105
theorem box12133_9_gram83_checked : box12133_9_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram82_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram83_run box12133_9_gram83_left_eq box12133_9_gram83_right_eq box12133_9_gram84_checked box12133_9_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
