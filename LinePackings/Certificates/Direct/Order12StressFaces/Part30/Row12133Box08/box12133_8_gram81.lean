module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

/-! # Gram checks for row 12133 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram80_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_8_gram81_run0 : Option (Grid 12) := box12133_8_gram81_run0Rows.map Grid.ofRows
private theorem box12133_8_gram81_run0_eq : (box12133_8_gram80_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_8_gram81_run0 := by decide +kernel

private theorem box12133_8_gram81_run : box12133_8_gram80_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_8_gram81_run0 :=
  box12133_8_gram81_run0_eq

private def box12133_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram81_run0 0 0 1 10 (45341255885944) false).map Grid.toRows)
private def box12133_8_gram81_left : Option (Grid 12) := box12133_8_gram81_leftRows.map Grid.ofRows
private theorem box12133_8_gram81_left_eq : splitChild? row12133Orientation.signs box12133_8_gram81_run0 0 0 1 10 (45341255885944) false = box12133_8_gram81_left := by decide +kernel

private def box12133_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram81_run0 0 0 1 10 (45341255885944) true).map Grid.toRows)
private def box12133_8_gram81_right : Option (Grid 12) := box12133_8_gram81_rightRows.map Grid.ofRows
private theorem box12133_8_gram81_right_eq : splitChild? row12133Orientation.signs box12133_8_gram81_run0 0 0 1 10 (45341255885944) true = box12133_8_gram81_right := by decide +kernel

private theorem box12133_8_gram82_run : box12133_8_gram81_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram81_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram81_left

private def box12133_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram81_left 0 0 1 8 (139403343787288) false).map Grid.toRows)
private def box12133_8_gram82_left : Option (Grid 12) := box12133_8_gram82_leftRows.map Grid.ofRows
private theorem box12133_8_gram82_left_eq : splitChild? row12133Orientation.signs box12133_8_gram81_left 0 0 1 8 (139403343787288) false = box12133_8_gram82_left := by decide +kernel

private def box12133_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram81_left 0 0 1 8 (139403343787288) true).map Grid.toRows)
private def box12133_8_gram82_right : Option (Grid 12) := box12133_8_gram82_rightRows.map Grid.ofRows
private theorem box12133_8_gram82_right_eq : splitChild? row12133Orientation.signs box12133_8_gram81_left 0 0 1 8 (139403343787288) true = box12133_8_gram82_right := by decide +kernel

private def box12133_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram82_left.bind (run row12133Orientation.signs 14 0x3240421021303240421042a190819031938493814381408187318031))).map Grid.toRows)
private def box12133_8_gram83_run0 : Option (Grid 12) := box12133_8_gram83_run0Rows.map Grid.ofRows
private theorem box12133_8_gram83_run0_eq : (box12133_8_gram82_left.bind (run row12133Orientation.signs 14 0x3240421021303240421042a190819031938493814381408187318031)) = box12133_8_gram83_run0 := by decide +kernel

private theorem box12133_8_gram83_run : box12133_8_gram82_left.bind (run row12133Orientation.signs 14 0x3240421021303240421042a190819031938493814381408187318031) = box12133_8_gram83_run0 :=
  box12133_8_gram83_run0_eq

private def box12133_8_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram83_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram83_left : Option (Grid 12) := box12133_8_gram83_leftRows.map Grid.ofRows
private theorem box12133_8_gram83_left_eq : splitChild? row12133Orientation.signs box12133_8_gram83_run0 0 0 4 8 (41458831926301) false = box12133_8_gram83_left := by decide +kernel

private def box12133_8_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram83_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram83_right : Option (Grid 12) := box12133_8_gram83_rightRows.map Grid.ofRows
private theorem box12133_8_gram83_right_eq : splitChild? row12133Orientation.signs box12133_8_gram83_run0 0 0 4 8 (41458831926301) true = box12133_8_gram83_right := by decide +kernel

private def box12133_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram83_left.bind (run row12133Orientation.signs 25 0x824032404210213032404210213032404210213054b8b3989381b731b580324051b8b498b198b09893849184908443814081))).map Grid.toRows)
private def box12133_8_gram84_run0 : Option (Grid 12) := box12133_8_gram84_run0Rows.map Grid.ofRows
private theorem box12133_8_gram84_run0_eq : (box12133_8_gram83_left.bind (run row12133Orientation.signs 25 0x824032404210213032404210213032404210213054b8b3989381b731b580324051b8b498b198b09893849184908443814081)) = box12133_8_gram84_run0 := by decide +kernel

private theorem box12133_8_gram84_run : box12133_8_gram83_left.bind (run row12133Orientation.signs 25 0x824032404210213032404210213032404210213054b8b3989381b731b580324051b8b498b198b09893849184908443814081) = box12133_8_gram84_run0 :=
  box12133_8_gram84_run0_eq

private def box12133_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram84_run0 0 0 1 10 (33786145142018) false).map Grid.toRows)
private def box12133_8_gram84_left : Option (Grid 12) := box12133_8_gram84_leftRows.map Grid.ofRows
private theorem box12133_8_gram84_left_eq : splitChild? row12133Orientation.signs box12133_8_gram84_run0 0 0 1 10 (33786145142018) false = box12133_8_gram84_left := by decide +kernel

private def box12133_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram84_run0 0 0 1 10 (33786145142018) true).map Grid.toRows)
private def box12133_8_gram84_right : Option (Grid 12) := box12133_8_gram84_rightRows.map Grid.ofRows
private theorem box12133_8_gram84_right_eq : splitChild? row12133Orientation.signs box12133_8_gram84_run0 0 0 1 10 (33786145142018) true = box12133_8_gram84_right := by decide +kernel

private def box12133_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram84_left.bind (run row12133Orientation.signs 24 0xb762b7a1b2a172a1ba71a271ba2172b6a285b7a1ba81a871b271a2718240421072b687b3b7a1ba81ba41a841b2312130))).map Grid.toRows)
private def box12133_8_gram85_run0 : Option (Grid 12) := box12133_8_gram85_run0Rows.map Grid.ofRows
private theorem box12133_8_gram85_run0_eq : (box12133_8_gram84_left.bind (run row12133Orientation.signs 24 0xb762b7a1b2a172a1ba71a271ba2172b6a285b7a1ba81a871b271a2718240421072b687b3b7a1ba81ba41a841b2312130)) = box12133_8_gram85_run0 := by decide +kernel

private theorem box12133_8_gram85_run : box12133_8_gram84_left.bind (run row12133Orientation.signs 24 0xb762b7a1b2a172a1ba71a271ba2172b6a285b7a1ba81a871b271a2718240421072b687b3b7a1ba81ba41a841b2312130) = box12133_8_gram85_run0 :=
  box12133_8_gram85_run0_eq

def box12133_8_gram85 : Tree 12 := .close 24 0xb762b7a1b2a172a1ba71a271ba2172b6a285b7a1ba81a871b271a2718240421072b687b3b7a1ba81ba41a841b2312130
private theorem box12133_8_gram85_checked : box12133_8_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram84_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram85_run (by decide +kernel)

private def box12133_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram84_right.bind (run row12133Orientation.signs 20 0xb13232b1b231b3212130321021baba85a285b1a2b5a1ba7182404210a28551a4ba81ba41a8412130))).map Grid.toRows)
private def box12133_8_gram86_run0 : Option (Grid 12) := box12133_8_gram86_run0Rows.map Grid.ofRows
private theorem box12133_8_gram86_run0_eq : (box12133_8_gram84_right.bind (run row12133Orientation.signs 20 0xb13232b1b231b3212130321021baba85a285b1a2b5a1ba7182404210a28551a4ba81ba41a8412130)) = box12133_8_gram86_run0 := by decide +kernel

private theorem box12133_8_gram86_run : box12133_8_gram84_right.bind (run row12133Orientation.signs 20 0xb13232b1b231b3212130321021baba85a285b1a2b5a1ba7182404210a28551a4ba81ba41a8412130) = box12133_8_gram86_run0 :=
  box12133_8_gram86_run0_eq

def box12133_8_gram86 : Tree 12 := .close 20 0xb13232b1b231b3212130321021baba85a285b1a2b5a1ba7182404210a28551a4ba81ba41a8412130
private theorem box12133_8_gram86_checked : box12133_8_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram86_run (by decide +kernel)

def box12133_8_gram84 : Tree 12 := .split 25 0x824032404210213032404210213032404210213054b8b3989381b731b580324051b8b498b198b09893849184908443814081 1 10 (33786145142018) box12133_8_gram85 box12133_8_gram86
private theorem box12133_8_gram84_checked : box12133_8_gram84.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram83_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram84_run box12133_8_gram84_left_eq box12133_8_gram84_right_eq box12133_8_gram85_checked box12133_8_gram86_checked

private def box12133_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram83_right.bind (run row12133Orientation.signs 21 0xb3213210b38421b3b2433240214021304320b384b18442b332404210b498b398b1989384438140812130))).map Grid.toRows)
private def box12133_8_gram87_run0 : Option (Grid 12) := box12133_8_gram87_run0Rows.map Grid.ofRows
private theorem box12133_8_gram87_run0_eq : (box12133_8_gram83_right.bind (run row12133Orientation.signs 21 0xb3213210b38421b3b2433240214021304320b384b18442b332404210b498b398b1989384438140812130)) = box12133_8_gram87_run0 := by decide +kernel

private theorem box12133_8_gram87_run : box12133_8_gram83_right.bind (run row12133Orientation.signs 21 0xb3213210b38421b3b2433240214021304320b384b18442b332404210b498b398b1989384438140812130) = box12133_8_gram87_run0 :=
  box12133_8_gram87_run0_eq

def box12133_8_gram87 : Tree 12 := .close 21 0xb3213210b38421b3b2433240214021304320b384b18442b332404210b498b398b1989384438140812130
private theorem box12133_8_gram87_checked : box12133_8_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram83_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram87_run (by decide +kernel)

def box12133_8_gram83 : Tree 12 := .split 14 0x3240421021303240421042a190819031938493814381408187318031 4 8 (41458831926301) box12133_8_gram84 box12133_8_gram87
private theorem box12133_8_gram83_checked : box12133_8_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram82_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram83_run box12133_8_gram83_left_eq box12133_8_gram83_right_eq box12133_8_gram84_checked box12133_8_gram87_checked

private theorem box12133_8_gram88_run : box12133_8_gram82_right.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram82_right :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram82_right

private def box12133_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram82_right 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram88_left : Option (Grid 12) := box12133_8_gram88_leftRows.map Grid.ofRows
private theorem box12133_8_gram88_left_eq : splitChild? row12133Orientation.signs box12133_8_gram82_right 0 0 4 8 (41458831926301) false = box12133_8_gram88_left := by decide +kernel

private def box12133_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram82_right 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram88_right : Option (Grid 12) := box12133_8_gram88_rightRows.map Grid.ofRows
private theorem box12133_8_gram88_right_eq : splitChild? row12133Orientation.signs box12133_8_gram82_right 0 0 4 8 (41458831926301) true = box12133_8_gram88_right := by decide +kernel

private def box12133_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram88_left.bind (run row12133Orientation.signs 16 0x54b85183b580b0319031b3985398b4819381b7314031b498b198938491844381))).map Grid.toRows)
private def box12133_8_gram89_run0 : Option (Grid 12) := box12133_8_gram89_run0Rows.map Grid.ofRows
private theorem box12133_8_gram89_run0_eq : (box12133_8_gram88_left.bind (run row12133Orientation.signs 16 0x54b85183b580b0319031b3985398b4819381b7314031b498b198938491844381)) = box12133_8_gram89_run0 := by decide +kernel

private theorem box12133_8_gram89_run : box12133_8_gram88_left.bind (run row12133Orientation.signs 16 0x54b85183b580b0319031b3985398b4819381b7314031b498b198938491844381) = box12133_8_gram89_run0 :=
  box12133_8_gram89_run0_eq

private def box12133_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram89_run0 0 0 1 10 (33786145142018) false).map Grid.toRows)
private def box12133_8_gram89_left : Option (Grid 12) := box12133_8_gram89_leftRows.map Grid.ofRows
private theorem box12133_8_gram89_left_eq : splitChild? row12133Orientation.signs box12133_8_gram89_run0 0 0 1 10 (33786145142018) false = box12133_8_gram89_left := by decide +kernel

private def box12133_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram89_run0 0 0 1 10 (33786145142018) true).map Grid.toRows)
private def box12133_8_gram89_right : Option (Grid 12) := box12133_8_gram89_rightRows.map Grid.ofRows
private theorem box12133_8_gram89_right_eq : splitChild? row12133Orientation.signs box12133_8_gram89_run0 0 0 1 10 (33786145142018) true = box12133_8_gram89_right := by decide +kernel

private def box12133_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram89_left.bind (run row12133Orientation.signs 32 0x31b0b062b27172b6b7a6607270a1ba71b27172b6b27172b6b7a6a07370a1ba71b27172b6b7a6a073b271a6b772b670b3a3b1b7a1b2a1ba71ba81ba41a841a041))).map Grid.toRows)
private def box12133_8_gram90_run0 : Option (Grid 12) := box12133_8_gram90_run0Rows.map Grid.ofRows
private theorem box12133_8_gram90_run0_eq : (box12133_8_gram89_left.bind (run row12133Orientation.signs 32 0x31b0b062b27172b6b7a6607270a1ba71b27172b6b27172b6b7a6a07370a1ba71b27172b6b7a6a073b271a6b772b670b3a3b1b7a1b2a1ba71ba81ba41a841a041)) = box12133_8_gram90_run0 := by decide +kernel

private theorem box12133_8_gram90_run : box12133_8_gram89_left.bind (run row12133Orientation.signs 32 0x31b0b062b27172b6b7a6607270a1ba71b27172b6b27172b6b7a6a07370a1ba71b27172b6b7a6a073b271a6b772b670b3a3b1b7a1b2a1ba71ba81ba41a841a041) = box12133_8_gram90_run0 :=
  box12133_8_gram90_run0_eq

def box12133_8_gram90 : Tree 12 := .close 32 0x31b0b062b27172b6b7a6607270a1ba71b27172b6b27172b6b7a6a07370a1ba71b27172b6b7a6a073b271a6b772b670b3a3b1b7a1b2a1ba71ba81ba41a841a041
private theorem box12133_8_gram90_checked : box12133_8_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram89_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram90_run (by decide +kernel)

private def box12133_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram89_right.bind (run row12133Orientation.signs 14 0xba85b5a1ba85b5a151a951a454b8b5a1ba7151a4ba81ba41a941a841))).map Grid.toRows)
private def box12133_8_gram91_run0 : Option (Grid 12) := box12133_8_gram91_run0Rows.map Grid.ofRows
private theorem box12133_8_gram91_run0_eq : (box12133_8_gram89_right.bind (run row12133Orientation.signs 14 0xba85b5a1ba85b5a151a951a454b8b5a1ba7151a4ba81ba41a941a841)) = box12133_8_gram91_run0 := by decide +kernel

private theorem box12133_8_gram91_run : box12133_8_gram89_right.bind (run row12133Orientation.signs 14 0xba85b5a1ba85b5a151a951a454b8b5a1ba7151a4ba81ba41a941a841) = box12133_8_gram91_run0 :=
  box12133_8_gram91_run0_eq

private def box12133_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram91_run0 0 0 1 8 (150688254206224) false).map Grid.toRows)
private def box12133_8_gram91_left : Option (Grid 12) := box12133_8_gram91_leftRows.map Grid.ofRows
private theorem box12133_8_gram91_left_eq : splitChild? row12133Orientation.signs box12133_8_gram91_run0 0 0 1 8 (150688254206224) false = box12133_8_gram91_left := by decide +kernel

private def box12133_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram91_run0 0 0 1 8 (150688254206224) true).map Grid.toRows)
private def box12133_8_gram91_right : Option (Grid 12) := box12133_8_gram91_rightRows.map Grid.ofRows
private theorem box12133_8_gram91_right_eq : splitChild? row12133Orientation.signs box12133_8_gram91_run0 0 0 1 8 (150688254206224) true = box12133_8_gram91_right := by decide +kernel

private def box12133_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram91_left.bind (run row12133Orientation.signs 21 0x715272a1a271a2512130321021b772b6b7a6b7a175a1b2a1ba71a251b73151b8b198a6b7ba85b7a1a841))).map Grid.toRows)
private def box12133_8_gram92_run0 : Option (Grid 12) := box12133_8_gram92_run0Rows.map Grid.ofRows
private theorem box12133_8_gram92_run0_eq : (box12133_8_gram91_left.bind (run row12133Orientation.signs 21 0x715272a1a271a2512130321021b772b6b7a6b7a175a1b2a1ba71a251b73151b8b198a6b7ba85b7a1a841)) = box12133_8_gram92_run0 := by decide +kernel

private theorem box12133_8_gram92_run : box12133_8_gram91_left.bind (run row12133Orientation.signs 21 0x715272a1a271a2512130321021b772b6b7a6b7a175a1b2a1ba71a251b73151b8b198a6b7ba85b7a1a841) = box12133_8_gram92_run0 :=
  box12133_8_gram92_run0_eq

def box12133_8_gram92 : Tree 12 := .close 21 0x715272a1a271a2512130321021b772b6b7a6b7a175a1b2a1ba71a251b73151b8b198a6b7ba85b7a1a841
private theorem box12133_8_gram92_checked : box12133_8_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram91_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram92_run (by decide +kernel)

private def box12133_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram91_right.bind (run row12133Orientation.signs 24 0xb052b5a1b2a1a2512130321021ba51a950a9b098ba71ba51a251a941a041b731903151b8b19850989184908140818031))).map Grid.toRows)
private def box12133_8_gram93_run0 : Option (Grid 12) := box12133_8_gram93_run0Rows.map Grid.ofRows
private theorem box12133_8_gram93_run0_eq : (box12133_8_gram91_right.bind (run row12133Orientation.signs 24 0xb052b5a1b2a1a2512130321021ba51a950a9b098ba71ba51a251a941a041b731903151b8b19850989184908140818031)) = box12133_8_gram93_run0 := by decide +kernel

private theorem box12133_8_gram93_run : box12133_8_gram91_right.bind (run row12133Orientation.signs 24 0xb052b5a1b2a1a2512130321021ba51a950a9b098ba71ba51a251a941a041b731903151b8b19850989184908140818031) = box12133_8_gram93_run0 :=
  box12133_8_gram93_run0_eq

def box12133_8_gram93 : Tree 12 := .close 24 0xb052b5a1b2a1a2512130321021ba51a950a9b098ba71ba51a251a941a041b731903151b8b19850989184908140818031
private theorem box12133_8_gram93_checked : box12133_8_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram91_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram93_run (by decide +kernel)

def box12133_8_gram91 : Tree 12 := .split 14 0xba85b5a1ba85b5a151a951a454b8b5a1ba7151a4ba81ba41a941a841 1 8 (150688254206224) box12133_8_gram92 box12133_8_gram93
private theorem box12133_8_gram91_checked : box12133_8_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram89_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram91_run box12133_8_gram91_left_eq box12133_8_gram91_right_eq box12133_8_gram92_checked box12133_8_gram93_checked

def box12133_8_gram89 : Tree 12 := .split 16 0x54b85183b580b0319031b3985398b4819381b7314031b498b198938491844381 1 10 (33786145142018) box12133_8_gram90 box12133_8_gram91
private theorem box12133_8_gram89_checked : box12133_8_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram88_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram89_run box12133_8_gram89_left_eq box12133_8_gram89_right_eq box12133_8_gram90_checked box12133_8_gram91_checked

private def box12133_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram88_right.bind (run row12133Orientation.signs 10 0xb731ba84b384b1845183b4985398b19893844381))).map Grid.toRows)
private def box12133_8_gram94_run0 : Option (Grid 12) := box12133_8_gram94_run0Rows.map Grid.ofRows
private theorem box12133_8_gram94_run0_eq : (box12133_8_gram88_right.bind (run row12133Orientation.signs 10 0xb731ba84b384b1845183b4985398b19893844381)) = box12133_8_gram94_run0 := by decide +kernel

private theorem box12133_8_gram94_run : box12133_8_gram88_right.bind (run row12133Orientation.signs 10 0xb731ba84b384b1845183b4985398b19893844381) = box12133_8_gram94_run0 :=
  box12133_8_gram94_run0_eq

private def box12133_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram94_run0 0 0 1 10 (33786145142018) false).map Grid.toRows)
private def box12133_8_gram94_left : Option (Grid 12) := box12133_8_gram94_leftRows.map Grid.ofRows
private theorem box12133_8_gram94_left_eq : splitChild? row12133Orientation.signs box12133_8_gram94_run0 0 0 1 10 (33786145142018) false = box12133_8_gram94_left := by decide +kernel

private def box12133_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram94_run0 0 0 1 10 (33786145142018) true).map Grid.toRows)
private def box12133_8_gram94_right : Option (Grid 12) := box12133_8_gram94_rightRows.map Grid.ofRows
private theorem box12133_8_gram94_right_eq : splitChild? row12133Orientation.signs box12133_8_gram94_run0 0 0 1 10 (33786145142018) true = box12133_8_gram94_right := by decide +kernel

private def box12133_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram94_left.bind (run row12133Orientation.signs 32 0x715275a12130321072b621a5b7a1a271518772b6ba85b7a175a1b2a1a871a2515187ba8587a1b5a175a1a871518787b3b7a1ba85b5a1a871518787b3b7a1ba85b5a1ba71a871ba8487b3b7a175a1ba41a841))).map Grid.toRows)
private def box12133_8_gram95_run0 : Option (Grid 12) := box12133_8_gram95_run0Rows.map Grid.ofRows
private theorem box12133_8_gram95_run0_eq : (box12133_8_gram94_left.bind (run row12133Orientation.signs 32 0x715275a12130321072b621a5b7a1a271518772b6ba85b7a175a1b2a1a871a2515187ba8587a1b5a175a1a871518787b3b7a1ba85b5a1a871518787b3b7a1ba85b5a1ba71a871ba8487b3b7a175a1ba41a841)) = box12133_8_gram95_run0 := by decide +kernel

private def box12133_8_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram95_run0.bind (run row12133Orientation.signs 9 0x715275a12130321072b621a5b7a1a2715187))).map Grid.toRows)
private def box12133_8_gram95_run32 : Option (Grid 12) := box12133_8_gram95_run32Rows.map Grid.ofRows
private theorem box12133_8_gram95_run32_eq : (box12133_8_gram95_run0.bind (run row12133Orientation.signs 9 0x715275a12130321072b621a5b7a1a2715187)) = box12133_8_gram95_run32 := by decide +kernel

private theorem box12133_8_gram95_run : box12133_8_gram94_left.bind (run row12133Orientation.signs 41 0x715275a12130321072b621a5b7a1a271518772b6ba85b7a175a1b2a1a871a2515187ba8587a1b5a175a1a871518787b3b7a1ba85b5a1a871518787b3b7a1ba85b5a1ba71a871ba8487b3b7a175a1ba41a841) = box12133_8_gram95_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x715275a12130321072b621a5b7a1a271518772b6ba85b7a175a1b2a1a871a2515187ba8587a1b5a175a1a871518787b3b7a1ba85b5a1a871518787b3b7a1ba85b5a1ba71a871ba8487b3b7a175a1ba41a841 box12133_8_gram95_run0_eq (box12133_8_gram95_run32_eq)

def box12133_8_gram95 : Tree 12 := .close 41 0x715275a12130321072b621a5b7a1a271518772b6ba85b7a175a1b2a1a871a2515187ba8587a1b5a175a1a871518787b3b7a1ba85b5a1a871518787b3b7a1ba85b5a1ba71a871ba8487b3b7a175a1ba41a841
private theorem box12133_8_gram95_checked : box12133_8_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram94_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram95_run (by decide +kernel)

private def box12133_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram94_right.bind (run row12133Orientation.signs 24 0x54b8ba8551a4b5a154b8ba85b5a1ba8551a4b5a154b8ba85b5a1ba8551a454b8b5a1ba85b5a1ba7142a1ba81ba41a841))).map Grid.toRows)
private def box12133_8_gram96_run0 : Option (Grid 12) := box12133_8_gram96_run0Rows.map Grid.ofRows
private theorem box12133_8_gram96_run0_eq : (box12133_8_gram94_right.bind (run row12133Orientation.signs 24 0x54b8ba8551a4b5a154b8ba85b5a1ba8551a4b5a154b8ba85b5a1ba8551a454b8b5a1ba85b5a1ba7142a1ba81ba41a841)) = box12133_8_gram96_run0 := by decide +kernel

private theorem box12133_8_gram96_run : box12133_8_gram94_right.bind (run row12133Orientation.signs 24 0x54b8ba8551a4b5a154b8ba85b5a1ba8551a4b5a154b8ba85b5a1ba8551a454b8b5a1ba85b5a1ba7142a1ba81ba41a841) = box12133_8_gram96_run0 :=
  box12133_8_gram96_run0_eq

private def box12133_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram96_run0 0 0 1 8 (150688254206224) false).map Grid.toRows)
private def box12133_8_gram96_left : Option (Grid 12) := box12133_8_gram96_leftRows.map Grid.ofRows
private theorem box12133_8_gram96_left_eq : splitChild? row12133Orientation.signs box12133_8_gram96_run0 0 0 1 8 (150688254206224) false = box12133_8_gram96_left := by decide +kernel

private def box12133_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram96_run0 0 0 1 8 (150688254206224) true).map Grid.toRows)
private def box12133_8_gram96_right : Option (Grid 12) := box12133_8_gram96_rightRows.map Grid.ofRows
private theorem box12133_8_gram96_right_eq : splitChild? row12133Orientation.signs box12133_8_gram96_run0 0 0 1 8 (150688254206224) true = box12133_8_gram96_right := by decide +kernel

private def box12133_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram96_left.bind (run row12133Orientation.signs 12 0x40b8b07670b360b3b7a1b731ba85b184b0844081a8418031))).map Grid.toRows)
private def box12133_8_gram97_run0 : Option (Grid 12) := box12133_8_gram97_run0Rows.map Grid.ofRows
private theorem box12133_8_gram97_run0_eq : (box12133_8_gram96_left.bind (run row12133Orientation.signs 12 0x40b8b07670b360b3b7a1b731ba85b184b0844081a8418031)) = box12133_8_gram97_run0 := by decide +kernel

private theorem box12133_8_gram97_run : box12133_8_gram96_left.bind (run row12133Orientation.signs 12 0x40b8b07670b360b3b7a1b731ba85b184b0844081a8418031) = box12133_8_gram97_run0 :=
  box12133_8_gram97_run0_eq

def box12133_8_gram97 : Tree 12 := .close 12 0x40b8b07670b360b3b7a1b731ba85b184b0844081a8418031
private theorem box12133_8_gram97_checked : box12133_8_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram96_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram97_run (by decide +kernel)

private def box12133_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram96_right.bind (run row12133Orientation.signs 32 0x21a772b6b276b762b7a1b2a1a271a2517251ba412140213072b6ba8551a442b35183b7a1b5a175a1b2a1ba71a251b7313240421054b85398b198ba8551a4b384938491845183b5a143814081a8418031))).map Grid.toRows)
private def box12133_8_gram98_run0 : Option (Grid 12) := box12133_8_gram98_run0Rows.map Grid.ofRows
private theorem box12133_8_gram98_run0_eq : (box12133_8_gram96_right.bind (run row12133Orientation.signs 32 0x21a772b6b276b762b7a1b2a1a271a2517251ba412140213072b6ba8551a442b35183b7a1b5a175a1b2a1ba71a251b7313240421054b85398b198ba8551a4b384938491845183b5a143814081a8418031)) = box12133_8_gram98_run0 := by decide +kernel

private def box12133_8_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram98_run0.bind (run row12133Orientation.signs 8 0x21a772b6b276b762b7a1b2a1a271a251))).map Grid.toRows)
private def box12133_8_gram98_run32 : Option (Grid 12) := box12133_8_gram98_run32Rows.map Grid.ofRows
private theorem box12133_8_gram98_run32_eq : (box12133_8_gram98_run0.bind (run row12133Orientation.signs 8 0x21a772b6b276b762b7a1b2a1a271a251)) = box12133_8_gram98_run32 := by decide +kernel

private theorem box12133_8_gram98_run : box12133_8_gram96_right.bind (run row12133Orientation.signs 40 0x21a772b6b276b762b7a1b2a1a271a2517251ba412140213072b6ba8551a442b35183b7a1b5a175a1b2a1ba71a251b7313240421054b85398b198ba8551a4b384938491845183b5a143814081a8418031) = box12133_8_gram98_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0x21a772b6b276b762b7a1b2a1a271a2517251ba412140213072b6ba8551a442b35183b7a1b5a175a1b2a1ba71a251b7313240421054b85398b198ba8551a4b384938491845183b5a143814081a8418031 box12133_8_gram98_run0_eq (box12133_8_gram98_run32_eq)

def box12133_8_gram98 : Tree 12 := .close 40 0x21a772b6b276b762b7a1b2a1a271a2517251ba412140213072b6ba8551a442b35183b7a1b5a175a1b2a1ba71a251b7313240421054b85398b198ba8551a4b384938491845183b5a143814081a8418031
private theorem box12133_8_gram98_checked : box12133_8_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram96_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram98_run (by decide +kernel)

def box12133_8_gram96 : Tree 12 := .split 24 0x54b8ba8551a4b5a154b8ba85b5a1ba8551a4b5a154b8ba85b5a1ba8551a454b8b5a1ba85b5a1ba7142a1ba81ba41a841 1 8 (150688254206224) box12133_8_gram97 box12133_8_gram98
private theorem box12133_8_gram96_checked : box12133_8_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram94_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram96_run box12133_8_gram96_left_eq box12133_8_gram96_right_eq box12133_8_gram97_checked box12133_8_gram98_checked

def box12133_8_gram94 : Tree 12 := .split 10 0xb731ba84b384b1845183b4985398b19893844381 1 10 (33786145142018) box12133_8_gram95 box12133_8_gram96
private theorem box12133_8_gram94_checked : box12133_8_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram88_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram94_run box12133_8_gram94_left_eq box12133_8_gram94_right_eq box12133_8_gram95_checked box12133_8_gram96_checked

def box12133_8_gram88 : Tree 12 := .split 0 0x0 4 8 (41458831926301) box12133_8_gram89 box12133_8_gram94
private theorem box12133_8_gram88_checked : box12133_8_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram82_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram88_run box12133_8_gram88_left_eq box12133_8_gram88_right_eq box12133_8_gram89_checked box12133_8_gram94_checked

def box12133_8_gram82 : Tree 12 := .split 0 0x0 1 8 (139403343787288) box12133_8_gram83 box12133_8_gram88
private theorem box12133_8_gram82_checked : box12133_8_gram82.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram81_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram82_run box12133_8_gram82_left_eq box12133_8_gram82_right_eq box12133_8_gram83_checked box12133_8_gram88_checked

private theorem box12133_8_gram99_run : box12133_8_gram81_right.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram81_right :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram81_right

private def box12133_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram81_right 0 0 1 8 (139403343787288) false).map Grid.toRows)
private def box12133_8_gram99_left : Option (Grid 12) := box12133_8_gram99_leftRows.map Grid.ofRows
private theorem box12133_8_gram99_left_eq : splitChild? row12133Orientation.signs box12133_8_gram81_right 0 0 1 8 (139403343787288) false = box12133_8_gram99_left := by decide +kernel

private def box12133_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram81_right 0 0 1 8 (139403343787288) true).map Grid.toRows)
private def box12133_8_gram99_right : Option (Grid 12) := box12133_8_gram99_rightRows.map Grid.ofRows
private theorem box12133_8_gram99_right_eq : splitChild? row12133Orientation.signs box12133_8_gram81_right 0 0 1 8 (139403343787288) true = box12133_8_gram99_right := by decide +kernel

private def box12133_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram99_left.bind (run row12133Orientation.signs 15 0x3240421042a121303240421042a190819031b19893849381438140818031))).map Grid.toRows)
private def box12133_8_gram100_run0 : Option (Grid 12) := box12133_8_gram100_run0Rows.map Grid.ofRows
private theorem box12133_8_gram100_run0_eq : (box12133_8_gram99_left.bind (run row12133Orientation.signs 15 0x3240421042a121303240421042a190819031b19893849381438140818031)) = box12133_8_gram100_run0 := by decide +kernel

private theorem box12133_8_gram100_run : box12133_8_gram99_left.bind (run row12133Orientation.signs 15 0x3240421042a121303240421042a190819031b19893849381438140818031) = box12133_8_gram100_run0 :=
  box12133_8_gram100_run0_eq

private def box12133_8_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram100_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram100_left : Option (Grid 12) := box12133_8_gram100_leftRows.map Grid.ofRows
private theorem box12133_8_gram100_left_eq : splitChild? row12133Orientation.signs box12133_8_gram100_run0 0 0 4 8 (41458831926301) false = box12133_8_gram100_left := by decide +kernel

private def box12133_8_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram100_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram100_right : Option (Grid 12) := box12133_8_gram100_rightRows.map Grid.ofRows
private theorem box12133_8_gram100_right_eq : splitChild? row12133Orientation.signs box12133_8_gram100_run0 0 0 4 8 (41458831926301) true = box12133_8_gram100_right := by decide +kernel

private def box12133_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram100_left.bind (run row12133Orientation.signs 17 0x54b8ba85b731b580324051b8b498b398b198b098938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_8_gram101_run0 : Option (Grid 12) := box12133_8_gram101_run0Rows.map Grid.ofRows
private theorem box12133_8_gram101_run0_eq : (box12133_8_gram100_left.bind (run row12133Orientation.signs 17 0x54b8ba85b731b580324051b8b498b398b198b098938491849084ba8143814081a841)) = box12133_8_gram101_run0 := by decide +kernel

private theorem box12133_8_gram101_run : box12133_8_gram100_left.bind (run row12133Orientation.signs 17 0x54b8ba85b731b580324051b8b498b398b198b098938491849084ba8143814081a841) = box12133_8_gram101_run0 :=
  box12133_8_gram101_run0_eq

private def box12133_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram101_run0 0 0 1 10 (56896366629870) false).map Grid.toRows)
private def box12133_8_gram101_left : Option (Grid 12) := box12133_8_gram101_leftRows.map Grid.ofRows
private theorem box12133_8_gram101_left_eq : splitChild? row12133Orientation.signs box12133_8_gram101_run0 0 0 1 10 (56896366629870) false = box12133_8_gram101_left := by decide +kernel

private def box12133_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram101_run0 0 0 1 10 (56896366629870) true).map Grid.toRows)
private def box12133_8_gram101_right : Option (Grid 12) := box12133_8_gram101_rightRows.map Grid.ofRows
private theorem box12133_8_gram101_right_eq : splitChild? row12133Orientation.signs box12133_8_gram101_run0 0 0 1 10 (56896366629870) true = box12133_8_gram101_right := by decide +kernel

private def box12133_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram101_left.bind (run row12133Orientation.signs 32 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b7318240421051b851a4b1a2b2a1213021ba54b8ba85a285b5a182403240421042b8ba8551a4b5a1b2a1213054b8ba85a285b5a1824032404210ba8551a442a121303240421042a1ba71a8412130))).map Grid.toRows)
private def box12133_8_gram102_run0 : Option (Grid 12) := box12133_8_gram102_run0Rows.map Grid.ofRows
private theorem box12133_8_gram102_run0_eq : (box12133_8_gram101_left.bind (run row12133Orientation.signs 32 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b7318240421051b851a4b1a2b2a1213021ba54b8ba85a285b5a182403240421042b8ba8551a4b5a1b2a1213054b8ba85a285b5a1824032404210ba8551a442a121303240421042a1ba71a8412130)) = box12133_8_gram102_run0 := by decide +kernel

private def box12133_8_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram102_run0.bind (run row12133Orientation.signs 23 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b7318240421051b851a4b1a2b2a1))).map Grid.toRows)
private def box12133_8_gram102_run32 : Option (Grid 12) := box12133_8_gram102_run32Rows.map Grid.ofRows
private theorem box12133_8_gram102_run32_eq : (box12133_8_gram102_run0.bind (run row12133Orientation.signs 23 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b7318240421051b851a4b1a2b2a1)) = box12133_8_gram102_run32 := by decide +kernel

private theorem box12133_8_gram102_run : box12133_8_gram101_left.bind (run row12133Orientation.signs 55 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b7318240421051b851a4b1a2b2a1213021ba54b8ba85a285b5a182403240421042b8ba8551a4b5a1b2a1213054b8ba85a285b5a1824032404210ba8551a442a121303240421042a1ba71a8412130) = box12133_8_gram102_run32 :=
  run_from_eq row12133Orientation.signs 32 23 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b7318240421051b851a4b1a2b2a1213021ba54b8ba85a285b5a182403240421042b8ba8551a4b5a1b2a1213054b8ba85a285b5a1824032404210ba8551a442a121303240421042a1ba71a8412130 box12133_8_gram102_run0_eq (box12133_8_gram102_run32_eq)

def box12133_8_gram102 : Tree 12 := .close 55 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b7318240421051b851a4b1a2b2a1213021ba54b8ba85a285b5a182403240421042b8ba8551a4b5a1b2a1213054b8ba85a285b5a1824032404210ba8551a442a121303240421042a1ba71a8412130
private theorem box12133_8_gram102_checked : box12133_8_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram101_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram102_run (by decide +kernel)

private def box12133_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram101_right.bind (run row12133Orientation.signs 9 0x324042a12130324051a951a442a1a941a041))).map Grid.toRows)
private def box12133_8_gram103_run0 : Option (Grid 12) := box12133_8_gram103_run0Rows.map Grid.ofRows
private theorem box12133_8_gram103_run0_eq : (box12133_8_gram101_right.bind (run row12133Orientation.signs 9 0x324042a12130324051a951a442a1a941a041)) = box12133_8_gram103_run0 := by decide +kernel

private theorem box12133_8_gram103_run : box12133_8_gram101_right.bind (run row12133Orientation.signs 9 0x324042a12130324051a951a442a1a941a041) = box12133_8_gram103_run0 :=
  box12133_8_gram103_run0_eq

private def box12133_8_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram103_run0 0 0 1 8 (128118433368351) false).map Grid.toRows)
private def box12133_8_gram103_left : Option (Grid 12) := box12133_8_gram103_leftRows.map Grid.ofRows
private theorem box12133_8_gram103_left_eq : splitChild? row12133Orientation.signs box12133_8_gram103_run0 0 0 1 8 (128118433368351) false = box12133_8_gram103_left := by decide +kernel

private def box12133_8_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram103_run0 0 0 1 8 (128118433368351) true).map Grid.toRows)
private def box12133_8_gram103_right : Option (Grid 12) := box12133_8_gram103_rightRows.map Grid.ofRows
private theorem box12133_8_gram103_right_eq : splitChild? row12133Orientation.signs box12133_8_gram103_run0 0 0 1 8 (128118433368351) true = box12133_8_gram103_right := by decide +kernel

private def box12133_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram103_left.bind (run row12133Orientation.signs 13 0xb3212130321021baba85a285b5a1ba818240b1984081a8418031))).map Grid.toRows)
private def box12133_8_gram104_run0 : Option (Grid 12) := box12133_8_gram104_run0Rows.map Grid.ofRows
private theorem box12133_8_gram104_run0_eq : (box12133_8_gram103_left.bind (run row12133Orientation.signs 13 0xb3212130321021baba85a285b5a1ba818240b1984081a8418031)) = box12133_8_gram104_run0 := by decide +kernel

private theorem box12133_8_gram104_run : box12133_8_gram103_left.bind (run row12133Orientation.signs 13 0xb3212130321021baba85a285b5a1ba818240b1984081a8418031) = box12133_8_gram104_run0 :=
  box12133_8_gram104_run0_eq

def box12133_8_gram104 : Tree 12 := .close 13 0xb3212130321021baba85a285b5a1ba818240b1984081a8418031
private theorem box12133_8_gram104_checked : box12133_8_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram103_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram104_run (by decide +kernel)

private def box12133_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram103_right.bind (run row12133Orientation.signs 32 0x21b0b2a0ba80b180a850a2502130321021ba50a9ba85a08550b2b052b5a1b2a1ba81a251a941a041a89050a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130))).map Grid.toRows)
private def box12133_8_gram105_run0 : Option (Grid 12) := box12133_8_gram105_run0Rows.map Grid.ofRows
private theorem box12133_8_gram105_run0_eq : (box12133_8_gram103_right.bind (run row12133Orientation.signs 32 0x21b0b2a0ba80b180a850a2502130321021ba50a9ba85a08550b2b052b5a1b2a1ba81a251a941a041a89050a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130)) = box12133_8_gram105_run0 := by decide +kernel

private def box12133_8_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram105_run0.bind (run row12133Orientation.signs 5 0x21b0b2a0ba80b180a850))).map Grid.toRows)
private def box12133_8_gram105_run32 : Option (Grid 12) := box12133_8_gram105_run32Rows.map Grid.ofRows
private theorem box12133_8_gram105_run32_eq : (box12133_8_gram105_run0.bind (run row12133Orientation.signs 5 0x21b0b2a0ba80b180a850)) = box12133_8_gram105_run32 := by decide +kernel

private theorem box12133_8_gram105_run : box12133_8_gram103_right.bind (run row12133Orientation.signs 37 0x21b0b2a0ba80b180a850a2502130321021ba50a9ba85a08550b2b052b5a1b2a1ba81a251a941a041a89050a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130) = box12133_8_gram105_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0x21b0b2a0ba80b180a850a2502130321021ba50a9ba85a08550b2b052b5a1b2a1ba81a251a941a041a89050a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130 box12133_8_gram105_run0_eq (box12133_8_gram105_run32_eq)

def box12133_8_gram105 : Tree 12 := .close 37 0x21b0b2a0ba80b180a850a2502130321021ba50a9ba85a08550b2b052b5a1b2a1ba81a251a941a041a89050a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130
private theorem box12133_8_gram105_checked : box12133_8_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram103_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram105_run (by decide +kernel)

def box12133_8_gram103 : Tree 12 := .split 9 0x324042a12130324051a951a442a1a941a041 1 8 (128118433368351) box12133_8_gram104 box12133_8_gram105
private theorem box12133_8_gram103_checked : box12133_8_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram101_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram103_run box12133_8_gram103_left_eq box12133_8_gram103_right_eq box12133_8_gram104_checked box12133_8_gram105_checked

def box12133_8_gram101 : Tree 12 := .split 17 0x54b8ba85b731b580324051b8b498b398b198b098938491849084ba8143814081a841 1 10 (56896366629870) box12133_8_gram102 box12133_8_gram103
private theorem box12133_8_gram101_checked : box12133_8_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram100_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram101_run box12133_8_gram101_left_eq box12133_8_gram101_right_eq box12133_8_gram102_checked box12133_8_gram103_checked

private def box12133_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram100_right.bind (run row12133Orientation.signs 20 0xb480b410841040b880b4b08440b3b06260b3b243b384b184b08432404210b49842a1438140812130))).map Grid.toRows)
private def box12133_8_gram106_run0 : Option (Grid 12) := box12133_8_gram106_run0Rows.map Grid.ofRows
private theorem box12133_8_gram106_run0_eq : (box12133_8_gram100_right.bind (run row12133Orientation.signs 20 0xb480b410841040b880b4b08440b3b06260b3b243b384b184b08432404210b49842a1438140812130)) = box12133_8_gram106_run0 := by decide +kernel

private theorem box12133_8_gram106_run : box12133_8_gram100_right.bind (run row12133Orientation.signs 20 0xb480b410841040b880b4b08440b3b06260b3b243b384b184b08432404210b49842a1438140812130) = box12133_8_gram106_run0 :=
  box12133_8_gram106_run0_eq

def box12133_8_gram106 : Tree 12 := .close 20 0xb480b410841040b880b4b08440b3b06260b3b243b384b184b08432404210b49842a1438140812130
private theorem box12133_8_gram106_checked : box12133_8_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram100_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram106_run (by decide +kernel)

def box12133_8_gram100 : Tree 12 := .split 15 0x3240421042a121303240421042a190819031b19893849381438140818031 4 8 (41458831926301) box12133_8_gram101 box12133_8_gram106
private theorem box12133_8_gram100_checked : box12133_8_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram99_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram100_run box12133_8_gram100_left_eq box12133_8_gram100_right_eq box12133_8_gram101_checked box12133_8_gram106_checked

private def box12133_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram99_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_8_gram107_run0 : Option (Grid 12) := box12133_8_gram107_run0Rows.map Grid.ofRows
private theorem box12133_8_gram107_run0_eq : (box12133_8_gram99_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_8_gram107_run0 := by decide +kernel

private theorem box12133_8_gram107_run : box12133_8_gram99_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_8_gram107_run0 :=
  box12133_8_gram107_run0_eq

private def box12133_8_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram107_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram107_left : Option (Grid 12) := box12133_8_gram107_leftRows.map Grid.ofRows
private theorem box12133_8_gram107_left_eq : splitChild? row12133Orientation.signs box12133_8_gram107_run0 0 0 4 8 (41458831926301) false = box12133_8_gram107_left := by decide +kernel

private def box12133_8_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram107_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram107_right : Option (Grid 12) := box12133_8_gram107_rightRows.map Grid.ofRows
private theorem box12133_8_gram107_right_eq : splitChild? row12133Orientation.signs box12133_8_gram107_run0 0 0 4 8 (41458831926301) true = box12133_8_gram107_right := by decide +kernel

private def box12133_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram107_left.bind (run row12133Orientation.signs 20 0xba8551a454b8509851839031b580b3985398b098b481938190314031b1989384918443814081a841))).map Grid.toRows)
private def box12133_8_gram108_run0 : Option (Grid 12) := box12133_8_gram108_run0Rows.map Grid.ofRows
private theorem box12133_8_gram108_run0_eq : (box12133_8_gram107_left.bind (run row12133Orientation.signs 20 0xba8551a454b8509851839031b580b3985398b098b481938190314031b1989384918443814081a841)) = box12133_8_gram108_run0 := by decide +kernel

private theorem box12133_8_gram108_run : box12133_8_gram107_left.bind (run row12133Orientation.signs 20 0xba8551a454b8509851839031b580b3985398b098b481938190314031b1989384918443814081a841) = box12133_8_gram108_run0 :=
  box12133_8_gram108_run0_eq

private def box12133_8_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram108_run0 0 0 1 10 (56896366629870) false).map Grid.toRows)
private def box12133_8_gram108_left : Option (Grid 12) := box12133_8_gram108_leftRows.map Grid.ofRows
private theorem box12133_8_gram108_left_eq : splitChild? row12133Orientation.signs box12133_8_gram108_run0 0 0 1 10 (56896366629870) false = box12133_8_gram108_left := by decide +kernel

private def box12133_8_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram108_run0 0 0 1 10 (56896366629870) true).map Grid.toRows)
private def box12133_8_gram108_right : Option (Grid 12) := box12133_8_gram108_rightRows.map Grid.ofRows
private theorem box12133_8_gram108_right_eq : splitChild? row12133Orientation.signs box12133_8_gram108_run0 0 0 1 10 (56896366629870) true = box12133_8_gram108_right := by decide +kernel

private def box12133_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram108_left.bind (run row12133Orientation.signs 10 0xba85b5a1ba85b5a1a25151a9ba81a941a841a041))).map Grid.toRows)
private def box12133_8_gram109_run0 : Option (Grid 12) := box12133_8_gram109_run0Rows.map Grid.ofRows
private theorem box12133_8_gram109_run0_eq : (box12133_8_gram108_left.bind (run row12133Orientation.signs 10 0xba85b5a1ba85b5a1a25151a9ba81a941a841a041)) = box12133_8_gram109_run0 := by decide +kernel

private theorem box12133_8_gram109_run : box12133_8_gram108_left.bind (run row12133Orientation.signs 10 0xba85b5a1ba85b5a1a25151a9ba81a941a841a041) = box12133_8_gram109_run0 :=
  box12133_8_gram109_run0_eq

private def box12133_8_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram109_run0 0 0 1 8 (150688254206224) false).map Grid.toRows)
private def box12133_8_gram109_left : Option (Grid 12) := box12133_8_gram109_leftRows.map Grid.ofRows
private theorem box12133_8_gram109_left_eq : splitChild? row12133Orientation.signs box12133_8_gram109_run0 0 0 1 8 (150688254206224) false = box12133_8_gram109_left := by decide +kernel

private def box12133_8_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram109_run0 0 0 1 8 (150688254206224) true).map Grid.toRows)
private def box12133_8_gram109_right : Option (Grid 12) := box12133_8_gram109_rightRows.map Grid.ofRows
private theorem box12133_8_gram109_right_eq : splitChild? row12133Orientation.signs box12133_8_gram109_run0 0 0 1 8 (150688254206224) true = box12133_8_gram109_right := by decide +kernel

private def box12133_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram109_left.bind (run row12133Orientation.signs 15 0xb052b5a1b2a150a1ba81ba51a251a04151b8b198b09890814081a8418031))).map Grid.toRows)
private def box12133_8_gram110_run0 : Option (Grid 12) := box12133_8_gram110_run0Rows.map Grid.ofRows
private theorem box12133_8_gram110_run0_eq : (box12133_8_gram109_left.bind (run row12133Orientation.signs 15 0xb052b5a1b2a150a1ba81ba51a251a04151b8b198b09890814081a8418031)) = box12133_8_gram110_run0 := by decide +kernel

private theorem box12133_8_gram110_run : box12133_8_gram109_left.bind (run row12133Orientation.signs 15 0xb052b5a1b2a150a1ba81ba51a251a04151b8b198b09890814081a8418031) = box12133_8_gram110_run0 :=
  box12133_8_gram110_run0_eq

def box12133_8_gram110 : Tree 12 := .close 15 0xb052b5a1b2a150a1ba81ba51a251a04151b8b198b09890814081a8418031
private theorem box12133_8_gram110_checked : box12133_8_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram109_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram110_run (by decide +kernel)

private def box12133_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram109_right.bind (run row12133Orientation.signs 26 0xb2a1ba51a251ba41a2b0b1802130321021ba51b8b198b098a095ba859184b493b052b5a1b2a150a1ba819381a0819081a8418031))).map Grid.toRows)
private def box12133_8_gram111_run0 : Option (Grid 12) := box12133_8_gram111_run0Rows.map Grid.ofRows
private theorem box12133_8_gram111_run0_eq : (box12133_8_gram109_right.bind (run row12133Orientation.signs 26 0xb2a1ba51a251ba41a2b0b1802130321021ba51b8b198b098a095ba859184b493b052b5a1b2a150a1ba819381a0819081a8418031)) = box12133_8_gram111_run0 := by decide +kernel

private theorem box12133_8_gram111_run : box12133_8_gram109_right.bind (run row12133Orientation.signs 26 0xb2a1ba51a251ba41a2b0b1802130321021ba51b8b198b098a095ba859184b493b052b5a1b2a150a1ba819381a0819081a8418031) = box12133_8_gram111_run0 :=
  box12133_8_gram111_run0_eq

def box12133_8_gram111 : Tree 12 := .close 26 0xb2a1ba51a251ba41a2b0b1802130321021ba51b8b198b098a095ba859184b493b052b5a1b2a150a1ba819381a0819081a8418031
private theorem box12133_8_gram111_checked : box12133_8_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram109_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram111_run (by decide +kernel)

def box12133_8_gram109 : Tree 12 := .split 10 0xba85b5a1ba85b5a1a25151a9ba81a941a841a041 1 8 (150688254206224) box12133_8_gram110 box12133_8_gram111
private theorem box12133_8_gram109_checked : box12133_8_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram108_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram109_run box12133_8_gram109_left_eq box12133_8_gram109_right_eq box12133_8_gram110_checked box12133_8_gram111_checked

private def box12133_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram108_right.bind (run row12133Orientation.signs 23 0xb052b231b031b1302130321021ba50a990b8ba85b052b2a1b581a25151a950a9a095ba85b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_8_gram112_run0 : Option (Grid 12) := box12133_8_gram112_run0Rows.map Grid.ofRows
private theorem box12133_8_gram112_run0_eq : (box12133_8_gram108_right.bind (run row12133Orientation.signs 23 0xb052b231b031b1302130321021ba50a990b8ba85b052b2a1b581a25151a950a9a095ba85b5a1ba81a941a841a041)) = box12133_8_gram112_run0 := by decide +kernel

private theorem box12133_8_gram112_run : box12133_8_gram108_right.bind (run row12133Orientation.signs 23 0xb052b231b031b1302130321021ba50a990b8ba85b052b2a1b581a25151a950a9a095ba85b5a1ba81a941a841a041) = box12133_8_gram112_run0 :=
  box12133_8_gram112_run0_eq

def box12133_8_gram112 : Tree 12 := .close 23 0xb052b231b031b1302130321021ba50a990b8ba85b052b2a1b581a25151a950a9a095ba85b5a1ba81a941a841a041
private theorem box12133_8_gram112_checked : box12133_8_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram108_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram112_run (by decide +kernel)

def box12133_8_gram108 : Tree 12 := .split 20 0xba8551a454b8509851839031b580b3985398b098b481938190314031b1989384918443814081a841 1 10 (56896366629870) box12133_8_gram109 box12133_8_gram112
private theorem box12133_8_gram108_checked : box12133_8_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram107_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram108_run box12133_8_gram108_left_eq box12133_8_gram108_right_eq box12133_8_gram109_checked box12133_8_gram112_checked

private def box12133_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram107_right.bind (run row12133Orientation.signs 15 0x51a454b8b580ba84b384b184b0845183b4985398b198938443814081a841))).map Grid.toRows)
private def box12133_8_gram113_run0 : Option (Grid 12) := box12133_8_gram113_run0Rows.map Grid.ofRows
private theorem box12133_8_gram113_run0_eq : (box12133_8_gram107_right.bind (run row12133Orientation.signs 15 0x51a454b8b580ba84b384b184b0845183b4985398b198938443814081a841)) = box12133_8_gram113_run0 := by decide +kernel

private theorem box12133_8_gram113_run : box12133_8_gram107_right.bind (run row12133Orientation.signs 15 0x51a454b8b580ba84b384b184b0845183b4985398b198938443814081a841) = box12133_8_gram113_run0 :=
  box12133_8_gram113_run0_eq

private def box12133_8_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram113_run0 0 0 1 10 (56896366629870) false).map Grid.toRows)
private def box12133_8_gram113_left : Option (Grid 12) := box12133_8_gram113_leftRows.map Grid.ofRows
private theorem box12133_8_gram113_left_eq : splitChild? row12133Orientation.signs box12133_8_gram113_run0 0 0 1 10 (56896366629870) false = box12133_8_gram113_left := by decide +kernel

private def box12133_8_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram113_run0 0 0 1 10 (56896366629870) true).map Grid.toRows)
private def box12133_8_gram113_right : Option (Grid 12) := box12133_8_gram113_rightRows.map Grid.ofRows
private theorem box12133_8_gram113_right_eq : splitChild? row12133Orientation.signs box12133_8_gram113_run0 0 0 1 10 (56896366629870) true = box12133_8_gram113_right := by decide +kernel

private def box12133_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram113_left.bind (run row12133Orientation.signs 21 0xa2b1a251ba412130321021ba51a4b1a2b2a1a2512130321021ba54b8ba85b5a1ba41ba85ba84a251a841))).map Grid.toRows)
private def box12133_8_gram114_run0 : Option (Grid 12) := box12133_8_gram114_run0Rows.map Grid.ofRows
private theorem box12133_8_gram114_run0_eq : (box12133_8_gram113_left.bind (run row12133Orientation.signs 21 0xa2b1a251ba412130321021ba51a4b1a2b2a1a2512130321021ba54b8ba85b5a1ba41ba85ba84a251a841)) = box12133_8_gram114_run0 := by decide +kernel

private theorem box12133_8_gram114_run : box12133_8_gram113_left.bind (run row12133Orientation.signs 21 0xa2b1a251ba412130321021ba51a4b1a2b2a1a2512130321021ba54b8ba85b5a1ba41ba85ba84a251a841) = box12133_8_gram114_run0 :=
  box12133_8_gram114_run0_eq

def box12133_8_gram114 : Tree 12 := .close 21 0xa2b1a251ba412130321021ba51a4b1a2b2a1a2512130321021ba54b8ba85b5a1ba41ba85ba84a251a841
private theorem box12133_8_gram114_checked : box12133_8_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram113_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram114_run (by decide +kernel)

private def box12133_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram113_right.bind (run row12133Orientation.signs 15 0x21a442b342a1a25142512130321021baba8551a4b5a154a1a251ba41a841))).map Grid.toRows)
private def box12133_8_gram115_run0 : Option (Grid 12) := box12133_8_gram115_run0Rows.map Grid.ofRows
private theorem box12133_8_gram115_run0_eq : (box12133_8_gram113_right.bind (run row12133Orientation.signs 15 0x21a442b342a1a25142512130321021baba8551a4b5a154a1a251ba41a841)) = box12133_8_gram115_run0 := by decide +kernel

private theorem box12133_8_gram115_run : box12133_8_gram113_right.bind (run row12133Orientation.signs 15 0x21a442b342a1a25142512130321021baba8551a4b5a154a1a251ba41a841) = box12133_8_gram115_run0 :=
  box12133_8_gram115_run0_eq

def box12133_8_gram115 : Tree 12 := .close 15 0x21a442b342a1a25142512130321021baba8551a4b5a154a1a251ba41a841
private theorem box12133_8_gram115_checked : box12133_8_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram113_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram115_run (by decide +kernel)

def box12133_8_gram113 : Tree 12 := .split 15 0x51a454b8b580ba84b384b184b0845183b4985398b198938443814081a841 1 10 (56896366629870) box12133_8_gram114 box12133_8_gram115
private theorem box12133_8_gram113_checked : box12133_8_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram107_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram113_run box12133_8_gram113_left_eq box12133_8_gram113_right_eq box12133_8_gram114_checked box12133_8_gram115_checked

def box12133_8_gram107 : Tree 12 := .split 1 0x8031 4 8 (41458831926301) box12133_8_gram108 box12133_8_gram113
private theorem box12133_8_gram107_checked : box12133_8_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram99_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram107_run box12133_8_gram107_left_eq box12133_8_gram107_right_eq box12133_8_gram108_checked box12133_8_gram113_checked

def box12133_8_gram99 : Tree 12 := .split 0 0x0 1 8 (139403343787288) box12133_8_gram100 box12133_8_gram107
private theorem box12133_8_gram99_checked : box12133_8_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram81_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram99_run box12133_8_gram99_left_eq box12133_8_gram99_right_eq box12133_8_gram100_checked box12133_8_gram107_checked

def box12133_8_gram81 : Tree 12 := .split 1 0x9184 1 10 (45341255885944) box12133_8_gram82 box12133_8_gram99
theorem box12133_8_gram81_checked : box12133_8_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram80_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram81_run box12133_8_gram81_left_eq box12133_8_gram81_right_eq box12133_8_gram82_checked box12133_8_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
