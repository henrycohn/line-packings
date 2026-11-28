module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1001_right.bind (run row17503Orientation.signs 8 0x95a353a89381a941a31091a891a4a981a081))).map Grid.toRows)
private def box17503_10_gram1053_run0 : Option (Grid 11) := box17503_10_gram1053_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1053_run0_eq : (box17503_10_gram1001_right.bind (run row17503Orientation.signs 8 0x95a353a89381a941a31091a891a4a981a081)) = box17503_10_gram1053_run0 := by decide +kernel

private def box17503_10_gram1053_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1053_run0.bind (run row17503Orientation.signs 1 0x95a3))).map Grid.toRows)
private def box17503_10_gram1053_run8 : Option (Grid 11) := box17503_10_gram1053_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1053_run8_eq : (box17503_10_gram1053_run0.bind (run row17503Orientation.signs 1 0x95a3)) = box17503_10_gram1053_run8 := by decide +kernel

private theorem box17503_10_gram1053_run : box17503_10_gram1001_right.bind (run row17503Orientation.signs 9 0x95a353a89381a941a31091a891a4a981a081) = box17503_10_gram1053_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x95a353a89381a941a31091a891a4a981a081 box17503_10_gram1053_run0_eq (box17503_10_gram1053_run8_eq)

private def box17503_10_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1053_run8 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram1053_left : Option (Grid 11) := box17503_10_gram1053_leftRows.map Grid.ofRows
private theorem box17503_10_gram1053_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1053_run8 0 0 8 10 (-123794306852361) false = box17503_10_gram1053_left := by decide +kernel

private def box17503_10_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1053_run8 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram1053_right : Option (Grid 11) := box17503_10_gram1053_rightRows.map Grid.ofRows
private theorem box17503_10_gram1053_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1053_run8 0 0 8 10 (-123794306852361) true = box17503_10_gram1053_right := by decide +kernel

private def box17503_10_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1053_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_10_gram1054_run0 : Option (Grid 11) := box17503_10_gram1054_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1054_run0_eq : (box17503_10_gram1053_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_10_gram1054_run0 := by decide +kernel

private theorem box17503_10_gram1054_run : box17503_10_gram1053_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_10_gram1054_run0 :=
  box17503_10_gram1054_run0_eq

def box17503_10_gram1054 : Tree 11 := .close 1 0xa081
private theorem box17503_10_gram1054_checked : box17503_10_gram1054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1053_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1054_run (by decide +kernel)

private def box17503_10_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1053_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_10_gram1055_run0 : Option (Grid 11) := box17503_10_gram1055_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1055_run0_eq : (box17503_10_gram1053_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_10_gram1055_run0 := by decide +kernel

private theorem box17503_10_gram1055_run : box17503_10_gram1053_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_10_gram1055_run0 :=
  box17503_10_gram1055_run0_eq

private def box17503_10_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1055_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram1055_left : Option (Grid 11) := box17503_10_gram1055_leftRows.map Grid.ofRows
private theorem box17503_10_gram1055_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1055_run0 0 0 1 8 (174642295447019) false = box17503_10_gram1055_left := by decide +kernel

private def box17503_10_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1055_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram1055_right : Option (Grid 11) := box17503_10_gram1055_rightRows.map Grid.ofRows
private theorem box17503_10_gram1055_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1055_run0 0 0 1 8 (174642295447019) true = box17503_10_gram1055_right := by decide +kernel

private def box17503_10_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1055_left.bind (run row17503Orientation.signs 5 0x5198718387a1a0818031))).map Grid.toRows)
private def box17503_10_gram1056_run0 : Option (Grid 11) := box17503_10_gram1056_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1056_run0_eq : (box17503_10_gram1055_left.bind (run row17503Orientation.signs 5 0x5198718387a1a0818031)) = box17503_10_gram1056_run0 := by decide +kernel

private theorem box17503_10_gram1056_run : box17503_10_gram1055_left.bind (run row17503Orientation.signs 5 0x5198718387a1a0818031) = box17503_10_gram1056_run0 :=
  box17503_10_gram1056_run0_eq

private def box17503_10_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1056_run0 0 0 1 10 (166788089175430) false).map Grid.toRows)
private def box17503_10_gram1056_left : Option (Grid 11) := box17503_10_gram1056_leftRows.map Grid.ofRows
private theorem box17503_10_gram1056_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1056_run0 0 0 1 10 (166788089175430) false = box17503_10_gram1056_left := by decide +kernel

private def box17503_10_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1056_run0 0 0 1 10 (166788089175430) true).map Grid.toRows)
private def box17503_10_gram1056_right : Option (Grid 11) := box17503_10_gram1056_rightRows.map Grid.ofRows
private theorem box17503_10_gram1056_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1056_run0 0 0 1 10 (166788089175430) true = box17503_10_gram1056_right := by decide +kernel

private def box17503_10_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1056_left.bind (run row17503Orientation.signs 8 0x867151a46194a94164a991a4a941a31091a484a154a140a1a941a031))).map Grid.toRows)
private def box17503_10_gram1057_run0 : Option (Grid 11) := box17503_10_gram1057_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1057_run0_eq : (box17503_10_gram1056_left.bind (run row17503Orientation.signs 8 0x867151a46194a94164a991a4a941a31091a484a154a140a1a941a031)) = box17503_10_gram1057_run0 := by decide +kernel

private def box17503_10_gram1057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1057_run0.bind (run row17503Orientation.signs 6 0x867151a46194a94164a991a4))).map Grid.toRows)
private def box17503_10_gram1057_run8 : Option (Grid 11) := box17503_10_gram1057_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1057_run8_eq : (box17503_10_gram1057_run0.bind (run row17503Orientation.signs 6 0x867151a46194a94164a991a4)) = box17503_10_gram1057_run8 := by decide +kernel

private theorem box17503_10_gram1057_run : box17503_10_gram1056_left.bind (run row17503Orientation.signs 14 0x867151a46194a94164a991a4a941a31091a484a154a140a1a941a031) = box17503_10_gram1057_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x867151a46194a94164a991a4a941a31091a484a154a140a1a941a031 box17503_10_gram1057_run0_eq (box17503_10_gram1057_run8_eq)

private def box17503_10_gram1057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1057_run8 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram1057_left : Option (Grid 11) := box17503_10_gram1057_leftRows.map Grid.ofRows
private theorem box17503_10_gram1057_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1057_run8 0 0 8 10 (-111268983051704) false = box17503_10_gram1057_left := by decide +kernel

private def box17503_10_gram1057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1057_run8 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram1057_right : Option (Grid 11) := box17503_10_gram1057_rightRows.map Grid.ofRows
private theorem box17503_10_gram1057_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1057_run8 0 0 8 10 (-111268983051704) true = box17503_10_gram1057_right := by decide +kernel

private def box17503_10_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1057_left.bind (run row17503Orientation.signs 8 0x906260526081867165719271725190315031215081a961a997a875a893a853a891a851a850a8a1986084508487a184a1a981))).map Grid.toRows)
private def box17503_10_gram1058_run0 : Option (Grid 11) := box17503_10_gram1058_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1058_run0_eq : (box17503_10_gram1057_left.bind (run row17503Orientation.signs 8 0x906260526081867165719271725190315031215081a961a997a875a893a853a891a851a850a8a1986084508487a184a1a981)) = box17503_10_gram1058_run0 := by decide +kernel

private def box17503_10_gram1058_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1058_run0.bind (run row17503Orientation.signs 8 0x906260526081867165719271725190315031215081a961a997a875a893a853a891a8))).map Grid.toRows)
private def box17503_10_gram1058_run8 : Option (Grid 11) := box17503_10_gram1058_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1058_run8_eq : (box17503_10_gram1058_run0.bind (run row17503Orientation.signs 8 0x906260526081867165719271725190315031215081a961a997a875a893a853a891a8)) = box17503_10_gram1058_run8 := by decide +kernel

private def box17503_10_gram1058_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1058_run8.bind (run row17503Orientation.signs 8 0x906260526081867165719271725190315031))).map Grid.toRows)
private def box17503_10_gram1058_run16 : Option (Grid 11) := box17503_10_gram1058_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1058_run16_eq : (box17503_10_gram1058_run8.bind (run row17503Orientation.signs 8 0x906260526081867165719271725190315031)) = box17503_10_gram1058_run16 := by decide +kernel

private def box17503_10_gram1058_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1058_run16.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_10_gram1058_run24 : Option (Grid 11) := box17503_10_gram1058_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1058_run24_eq : (box17503_10_gram1058_run16.bind (run row17503Orientation.signs 1 0x9062)) = box17503_10_gram1058_run24 := by decide +kernel

private theorem box17503_10_gram1058_run : box17503_10_gram1057_left.bind (run row17503Orientation.signs 25 0x906260526081867165719271725190315031215081a961a997a875a893a853a891a851a850a8a1986084508487a184a1a981) = box17503_10_gram1058_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x906260526081867165719271725190315031215081a961a997a875a893a853a891a851a850a8a1986084508487a184a1a981 box17503_10_gram1058_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x906260526081867165719271725190315031215081a961a997a875a893a853a891a8 box17503_10_gram1058_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x906260526081867165719271725190315031 box17503_10_gram1058_run16_eq (box17503_10_gram1058_run24_eq)))

def box17503_10_gram1058 : Tree 11 := .close 25 0x906260526081867165719271725190315031215081a961a997a875a893a853a891a851a850a8a1986084508487a184a1a981
private theorem box17503_10_gram1058_checked : box17503_10_gram1058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1057_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1058_run (by decide +kernel)

private def box17503_10_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1057_right.bind (run row17503Orientation.signs 8 0x6052608165715061618061306520631061946084605286906480659850989062605292719031503197a895a86598519892856084849193818671a94195a875a853a891a861a8))).map Grid.toRows)
private def box17503_10_gram1059_run0 : Option (Grid 11) := box17503_10_gram1059_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1059_run0_eq : (box17503_10_gram1057_right.bind (run row17503Orientation.signs 8 0x6052608165715061618061306520631061946084605286906480659850989062605292719031503197a895a86598519892856084849193818671a94195a875a853a891a861a8)) = box17503_10_gram1059_run0 := by decide +kernel

private def box17503_10_gram1059_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1059_run0.bind (run row17503Orientation.signs 8 0x6052608165715061618061306520631061946084605286906480659850989062605292719031503197a895a865985198928560848491))).map Grid.toRows)
private def box17503_10_gram1059_run8 : Option (Grid 11) := box17503_10_gram1059_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1059_run8_eq : (box17503_10_gram1059_run0.bind (run row17503Orientation.signs 8 0x6052608165715061618061306520631061946084605286906480659850989062605292719031503197a895a865985198928560848491)) = box17503_10_gram1059_run8 := by decide +kernel

private def box17503_10_gram1059_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1059_run8.bind (run row17503Orientation.signs 8 0x6052608165715061618061306520631061946084605286906480659850989062605292719031))).map Grid.toRows)
private def box17503_10_gram1059_run16 : Option (Grid 11) := box17503_10_gram1059_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1059_run16_eq : (box17503_10_gram1059_run8.bind (run row17503Orientation.signs 8 0x6052608165715061618061306520631061946084605286906480659850989062605292719031)) = box17503_10_gram1059_run16 := by decide +kernel

private def box17503_10_gram1059_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1059_run16.bind (run row17503Orientation.signs 8 0x60526081657150616180613065206310619460846052))).map Grid.toRows)
private def box17503_10_gram1059_run24 : Option (Grid 11) := box17503_10_gram1059_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1059_run24_eq : (box17503_10_gram1059_run16.bind (run row17503Orientation.signs 8 0x60526081657150616180613065206310619460846052)) = box17503_10_gram1059_run24 := by decide +kernel

private def box17503_10_gram1059_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1059_run24.bind (run row17503Orientation.signs 3 0x605260816571))).map Grid.toRows)
private def box17503_10_gram1059_run32 : Option (Grid 11) := box17503_10_gram1059_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1059_run32_eq : (box17503_10_gram1059_run24.bind (run row17503Orientation.signs 3 0x605260816571)) = box17503_10_gram1059_run32 := by decide +kernel

private theorem box17503_10_gram1059_run : box17503_10_gram1057_right.bind (run row17503Orientation.signs 35 0x6052608165715061618061306520631061946084605286906480659850989062605292719031503197a895a86598519892856084849193818671a94195a875a853a891a861a8) = box17503_10_gram1059_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x6052608165715061618061306520631061946084605286906480659850989062605292719031503197a895a86598519892856084849193818671a94195a875a853a891a861a8 box17503_10_gram1059_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x6052608165715061618061306520631061946084605286906480659850989062605292719031503197a895a865985198928560848491 box17503_10_gram1059_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x6052608165715061618061306520631061946084605286906480659850989062605292719031 box17503_10_gram1059_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x60526081657150616180613065206310619460846052 box17503_10_gram1059_run24_eq (box17503_10_gram1059_run32_eq))))

def box17503_10_gram1059 : Tree 11 := .close 35 0x6052608165715061618061306520631061946084605286906480659850989062605292719031503197a895a86598519892856084849193818671a94195a875a853a891a861a8
private theorem box17503_10_gram1059_checked : box17503_10_gram1059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1057_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1059_run (by decide +kernel)

def box17503_10_gram1057 : Tree 11 := .split 14 0x867151a46194a94164a991a4a941a31091a484a154a140a1a941a031 8 10 (-111268983051704) box17503_10_gram1058 box17503_10_gram1059
private theorem box17503_10_gram1057_checked : box17503_10_gram1057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1056_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1057_run box17503_10_gram1057_left_eq box17503_10_gram1057_right_eq box17503_10_gram1058_checked box17503_10_gram1059_checked

private def box17503_10_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1056_right.bind (run row17503Orientation.signs 1 0x83a1))).map Grid.toRows)
private def box17503_10_gram1060_run0 : Option (Grid 11) := box17503_10_gram1060_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1060_run0_eq : (box17503_10_gram1056_right.bind (run row17503Orientation.signs 1 0x83a1)) = box17503_10_gram1060_run0 := by decide +kernel

private theorem box17503_10_gram1060_run : box17503_10_gram1056_right.bind (run row17503Orientation.signs 1 0x83a1) = box17503_10_gram1060_run0 :=
  box17503_10_gram1060_run0_eq

def box17503_10_gram1060 : Tree 11 := .close 1 0x83a1
private theorem box17503_10_gram1060_checked : box17503_10_gram1060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1056_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1060_run (by decide +kernel)

def box17503_10_gram1056 : Tree 11 := .split 5 0x5198718387a1a0818031 1 10 (166788089175430) box17503_10_gram1057 box17503_10_gram1060
private theorem box17503_10_gram1056_checked : box17503_10_gram1056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1055_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1056_run box17503_10_gram1056_left_eq box17503_10_gram1056_right_eq box17503_10_gram1057_checked box17503_10_gram1060_checked

private def box17503_10_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1055_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_10_gram1061_run0 : Option (Grid 11) := box17503_10_gram1061_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1061_run0_eq : (box17503_10_gram1055_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_10_gram1061_run0 := by decide +kernel

private theorem box17503_10_gram1061_run : box17503_10_gram1055_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_10_gram1061_run0 :=
  box17503_10_gram1061_run0_eq

def box17503_10_gram1061 : Tree 11 := .close 1 0xa081
private theorem box17503_10_gram1061_checked : box17503_10_gram1061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1055_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1061_run (by decide +kernel)

def box17503_10_gram1055 : Tree 11 := .split 1 0x91a8 1 8 (174642295447019) box17503_10_gram1056 box17503_10_gram1061
private theorem box17503_10_gram1055_checked : box17503_10_gram1055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1053_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1055_run box17503_10_gram1055_left_eq box17503_10_gram1055_right_eq box17503_10_gram1056_checked box17503_10_gram1061_checked

def box17503_10_gram1053 : Tree 11 := .split 9 0x95a353a89381a941a31091a891a4a981a081 8 10 (-123794306852361) box17503_10_gram1054 box17503_10_gram1055
theorem box17503_10_gram1053_checked : box17503_10_gram1053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1001_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1053_run box17503_10_gram1053_left_eq box17503_10_gram1053_right_eq box17503_10_gram1054_checked box17503_10_gram1055_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
