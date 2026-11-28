module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

/-! # Gram checks for row 27919 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram101_right.bind (run row27919Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27919_10_gram117_run0 : Option (Grid 12) := box27919_10_gram117_run0Rows.map Grid.ofRows
private theorem box27919_10_gram117_run0_eq : (box27919_10_gram101_right.bind (run row27919Orientation.signs 2 0x85415471)) = box27919_10_gram117_run0 := by decide +kernel

private theorem box27919_10_gram117_run : box27919_10_gram101_right.bind (run row27919Orientation.signs 2 0x85415471) = box27919_10_gram117_run0 :=
  box27919_10_gram117_run0_eq

private def box27919_10_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram117_run0 0 0 3 7 (81732581130038) false).map Grid.toRows)
private def box27919_10_gram117_left : Option (Grid 12) := box27919_10_gram117_leftRows.map Grid.ofRows
private theorem box27919_10_gram117_left_eq : splitChild? row27919Orientation.signs box27919_10_gram117_run0 0 0 3 7 (81732581130038) false = box27919_10_gram117_left := by decide +kernel

private def box27919_10_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram117_run0 0 0 3 7 (81732581130038) true).map Grid.toRows)
private def box27919_10_gram117_right : Option (Grid 12) := box27919_10_gram117_rightRows.map Grid.ofRows
private theorem box27919_10_gram117_right_eq : splitChild? row27919Orientation.signs box27919_10_gram117_run0 0 0 3 7 (81732581130038) true = box27919_10_gram117_right := by decide +kernel

private def box27919_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram117_left.bind (run row27919Orientation.signs 7 0x9875437597838573985397535371))).map Grid.toRows)
private def box27919_10_gram118_run0 : Option (Grid 12) := box27919_10_gram118_run0Rows.map Grid.ofRows
private theorem box27919_10_gram118_run0_eq : (box27919_10_gram117_left.bind (run row27919Orientation.signs 7 0x9875437597838573985397535371)) = box27919_10_gram118_run0 := by decide +kernel

private theorem box27919_10_gram118_run : box27919_10_gram117_left.bind (run row27919Orientation.signs 7 0x9875437597838573985397535371) = box27919_10_gram118_run0 :=
  box27919_10_gram118_run0_eq

private def box27919_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram118_run0 0 0 1 7 (-81005383912853) false).map Grid.toRows)
private def box27919_10_gram118_left : Option (Grid 12) := box27919_10_gram118_leftRows.map Grid.ofRows
private theorem box27919_10_gram118_left_eq : splitChild? row27919Orientation.signs box27919_10_gram118_run0 0 0 1 7 (-81005383912853) false = box27919_10_gram118_left := by decide +kernel

private def box27919_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram118_run0 0 0 1 7 (-81005383912853) true).map Grid.toRows)
private def box27919_10_gram118_right : Option (Grid 12) := box27919_10_gram118_rightRows.map Grid.ofRows
private theorem box27919_10_gram118_right_eq : splitChild? row27919Orientation.signs box27919_10_gram118_run0 0 0 1 7 (-81005383912853) true = box27919_10_gram118_right := by decide +kernel

private def box27919_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram118_left.bind (run row27919Orientation.signs 3 0x321021733210))).map Grid.toRows)
private def box27919_10_gram119_run0 : Option (Grid 12) := box27919_10_gram119_run0Rows.map Grid.ofRows
private theorem box27919_10_gram119_run0_eq : (box27919_10_gram118_left.bind (run row27919Orientation.signs 3 0x321021733210)) = box27919_10_gram119_run0 := by decide +kernel

private theorem box27919_10_gram119_run : box27919_10_gram118_left.bind (run row27919Orientation.signs 3 0x321021733210) = box27919_10_gram119_run0 :=
  box27919_10_gram119_run0_eq

private def box27919_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram119_run0 0 0 3 7 (75999894903459) false).map Grid.toRows)
private def box27919_10_gram119_left : Option (Grid 12) := box27919_10_gram119_leftRows.map Grid.ofRows
private theorem box27919_10_gram119_left_eq : splitChild? row27919Orientation.signs box27919_10_gram119_run0 0 0 3 7 (75999894903459) false = box27919_10_gram119_left := by decide +kernel

private def box27919_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram119_run0 0 0 3 7 (75999894903459) true).map Grid.toRows)
private def box27919_10_gram119_right : Option (Grid 12) := box27919_10_gram119_rightRows.map Grid.ofRows
private theorem box27919_10_gram119_right_eq : splitChild? row27919Orientation.signs box27919_10_gram119_run0 0 0 3 7 (75999894903459) true = box27919_10_gram119_right := by decide +kernel

private def box27919_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram119_left.bind (run row27919Orientation.signs 4 0x9783987397535371))).map Grid.toRows)
private def box27919_10_gram120_run0 : Option (Grid 12) := box27919_10_gram120_run0Rows.map Grid.ofRows
private theorem box27919_10_gram120_run0_eq : (box27919_10_gram119_left.bind (run row27919Orientation.signs 4 0x9783987397535371)) = box27919_10_gram120_run0 := by decide +kernel

private theorem box27919_10_gram120_run : box27919_10_gram119_left.bind (run row27919Orientation.signs 4 0x9783987397535371) = box27919_10_gram120_run0 :=
  box27919_10_gram120_run0_eq

private def box27919_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram120_run0 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27919_10_gram120_left : Option (Grid 12) := box27919_10_gram120_leftRows.map Grid.ofRows
private theorem box27919_10_gram120_left_eq : splitChild? row27919Orientation.signs box27919_10_gram120_run0 0 0 1 7 (-86665350417713) false = box27919_10_gram120_left := by decide +kernel

private def box27919_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram120_run0 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27919_10_gram120_right : Option (Grid 12) := box27919_10_gram120_rightRows.map Grid.ofRows
private theorem box27919_10_gram120_right_eq : splitChild? row27919Orientation.signs box27919_10_gram120_run0 0 0 1 7 (-86665350417713) true = box27919_10_gram120_right := by decide +kernel

private def box27919_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram120_left.bind (run row27919Orientation.signs 32 0xa593a543a352a540a395a295a095a593a543a062a352a39152875087a2956084a574a274a174857382739253a79184715341a04142314031218032705287a194857382739173817390738073507397539453547153714371827132717031))).map Grid.toRows)
private def box27919_10_gram121_run0 : Option (Grid 12) := box27919_10_gram121_run0Rows.map Grid.ofRows
private theorem box27919_10_gram121_run0_eq : (box27919_10_gram120_left.bind (run row27919Orientation.signs 32 0xa593a543a352a540a395a295a095a593a543a062a352a39152875087a2956084a574a274a174857382739253a79184715341a04142314031218032705287a194857382739173817390738073507397539453547153714371827132717031)) = box27919_10_gram121_run0 := by decide +kernel

private def box27919_10_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram121_run0.bind (run row27919Orientation.signs 15 0xa593a543a352a540a395a295a095a593a543a062a352a39152875087a295))).map Grid.toRows)
private def box27919_10_gram121_run32 : Option (Grid 12) := box27919_10_gram121_run32Rows.map Grid.ofRows
private theorem box27919_10_gram121_run32_eq : (box27919_10_gram121_run0.bind (run row27919Orientation.signs 15 0xa593a543a352a540a395a295a095a593a543a062a352a39152875087a295)) = box27919_10_gram121_run32 := by decide +kernel

private theorem box27919_10_gram121_run : box27919_10_gram120_left.bind (run row27919Orientation.signs 47 0xa593a543a352a540a395a295a095a593a543a062a352a39152875087a2956084a574a274a174857382739253a79184715341a04142314031218032705287a194857382739173817390738073507397539453547153714371827132717031) = box27919_10_gram121_run32 :=
  run_from_eq row27919Orientation.signs 32 15 0xa593a543a352a540a395a295a095a593a543a062a352a39152875087a2956084a574a274a174857382739253a79184715341a04142314031218032705287a194857382739173817390738073507397539453547153714371827132717031 box27919_10_gram121_run0_eq (box27919_10_gram121_run32_eq)

def box27919_10_gram121 : Tree 12 := .close 47 0xa593a543a352a540a395a295a095a593a543a062a352a39152875087a2956084a574a274a174857382739253a79184715341a04142314031218032705287a194857382739173817390738073507397539453547153714371827132717031
private theorem box27919_10_gram121_checked : box27919_10_gram121.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram120_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram121_run (by decide +kernel)

private def box27919_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram120_right.bind (run row27919Orientation.signs 31 0xa593a543a352a395a295a574a793a593a352a391a295a574a274a17452739253a79153414231218082703270a19491738073975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram122_run0 : Option (Grid 12) := box27919_10_gram122_run0Rows.map Grid.ofRows
private theorem box27919_10_gram122_run0_eq : (box27919_10_gram120_right.bind (run row27919Orientation.signs 31 0xa593a543a352a395a295a574a793a593a352a391a295a574a274a17452739253a79153414231218082703270a19491738073975394535471537143717031)) = box27919_10_gram122_run0 := by decide +kernel

private theorem box27919_10_gram122_run : box27919_10_gram120_right.bind (run row27919Orientation.signs 31 0xa593a543a352a395a295a574a793a593a352a391a295a574a274a17452739253a79153414231218082703270a19491738073975394535471537143717031) = box27919_10_gram122_run0 :=
  box27919_10_gram122_run0_eq

def box27919_10_gram122 : Tree 12 := .close 31 0xa593a543a352a395a295a574a793a593a352a391a295a574a274a17452739253a79153414231218082703270a19491738073975394535471537143717031
private theorem box27919_10_gram122_checked : box27919_10_gram122.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram120_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram122_run (by decide +kernel)

def box27919_10_gram120 : Tree 12 := .split 4 0x9783987397535371 1 7 (-86665350417713) box27919_10_gram121 box27919_10_gram122
private theorem box27919_10_gram120_checked : box27919_10_gram120.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram119_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram120_run box27919_10_gram120_left_eq box27919_10_gram120_right_eq box27919_10_gram121_checked box27919_10_gram122_checked

private def box27919_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram119_right.bind (run row27919Orientation.signs 8 0x82734280327097838273807332717031))).map Grid.toRows)
private def box27919_10_gram123_run0 : Option (Grid 12) := box27919_10_gram123_run0Rows.map Grid.ofRows
private theorem box27919_10_gram123_run0_eq : (box27919_10_gram119_right.bind (run row27919Orientation.signs 8 0x82734280327097838273807332717031)) = box27919_10_gram123_run0 := by decide +kernel

private theorem box27919_10_gram123_run : box27919_10_gram119_right.bind (run row27919Orientation.signs 8 0x82734280327097838273807332717031) = box27919_10_gram123_run0 :=
  box27919_10_gram123_run0_eq

private def box27919_10_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram123_run0 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27919_10_gram123_left : Option (Grid 12) := box27919_10_gram123_leftRows.map Grid.ofRows
private theorem box27919_10_gram123_left_eq : splitChild? row27919Orientation.signs box27919_10_gram123_run0 0 0 1 7 (-86665350417713) false = box27919_10_gram123_left := by decide +kernel

private def box27919_10_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram123_run0 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27919_10_gram123_right : Option (Grid 12) := box27919_10_gram123_rightRows.map Grid.ofRows
private theorem box27919_10_gram123_right_eq : splitChild? row27919Orientation.signs box27919_10_gram123_run0 0 0 1 7 (-86665350417713) true = box27919_10_gram123_right := by decide +kernel

private def box27919_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram123_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a754a793a593a753a543a352a540a395a295a095a593a543a062a352a391a291528750876084a574a174857392739253a791847182715341a041403121803270a19491738173907380739753945354715371437132717031))).map Grid.toRows)
private def box27919_10_gram124_run0 : Option (Grid 12) := box27919_10_gram124_run0Rows.map Grid.ofRows
private theorem box27919_10_gram124_run0_eq : (box27919_10_gram123_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a754a793a593a753a543a352a540a395a295a095a593a543a062a352a391a291528750876084a574a174857392739253a791847182715341a041403121803270a19491738173907380739753945354715371437132717031)) = box27919_10_gram124_run0 := by decide +kernel

private def box27919_10_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram124_run0.bind (run row27919Orientation.signs 15 0x32a5a395a574a754a793a593a753a543a352a540a395a295a095a593a543))).map Grid.toRows)
private def box27919_10_gram124_run32 : Option (Grid 12) := box27919_10_gram124_run32Rows.map Grid.ofRows
private theorem box27919_10_gram124_run32_eq : (box27919_10_gram124_run0.bind (run row27919Orientation.signs 15 0x32a5a395a574a754a793a593a753a543a352a540a395a295a095a593a543)) = box27919_10_gram124_run32 := by decide +kernel

private theorem box27919_10_gram124_run : box27919_10_gram123_left.bind (run row27919Orientation.signs 47 0x32a5a395a574a754a793a593a753a543a352a540a395a295a095a593a543a062a352a391a291528750876084a574a174857392739253a791847182715341a041403121803270a19491738173907380739753945354715371437132717031) = box27919_10_gram124_run32 :=
  run_from_eq row27919Orientation.signs 32 15 0x32a5a395a574a754a793a593a753a543a352a540a395a295a095a593a543a062a352a391a291528750876084a574a174857392739253a791847182715341a041403121803270a19491738173907380739753945354715371437132717031 box27919_10_gram124_run0_eq (box27919_10_gram124_run32_eq)

def box27919_10_gram124 : Tree 12 := .close 47 0x32a5a395a574a754a793a593a753a543a352a540a395a295a095a593a543a062a352a391a291528750876084a574a174857392739253a791847182715341a041403121803270a19491738173907380739753945354715371437132717031
private theorem box27919_10_gram124_checked : box27919_10_gram124.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram123_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram124_run (by decide +kernel)

private def box27919_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram123_right.bind (run row27919Orientation.signs 32 0xa354a593a352a281a395a574a174a593a352a742a891a7914271a8412180a295a574a274a17482739253a7914271218032705287a194987385739173817380739753945354715371437182717031))).map Grid.toRows)
private def box27919_10_gram125_run0 : Option (Grid 12) := box27919_10_gram125_run0Rows.map Grid.ofRows
private theorem box27919_10_gram125_run0_eq : (box27919_10_gram123_right.bind (run row27919Orientation.signs 32 0xa354a593a352a281a395a574a174a593a352a742a891a7914271a8412180a295a574a274a17482739253a7914271218032705287a194987385739173817380739753945354715371437182717031)) = box27919_10_gram125_run0 := by decide +kernel

private def box27919_10_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram125_run0.bind (run row27919Orientation.signs 7 0xa354a593a352a281a395a574a174))).map Grid.toRows)
private def box27919_10_gram125_run32 : Option (Grid 12) := box27919_10_gram125_run32Rows.map Grid.ofRows
private theorem box27919_10_gram125_run32_eq : (box27919_10_gram125_run0.bind (run row27919Orientation.signs 7 0xa354a593a352a281a395a574a174)) = box27919_10_gram125_run32 := by decide +kernel

private theorem box27919_10_gram125_run : box27919_10_gram123_right.bind (run row27919Orientation.signs 39 0xa354a593a352a281a395a574a174a593a352a742a891a7914271a8412180a295a574a274a17482739253a7914271218032705287a194987385739173817380739753945354715371437182717031) = box27919_10_gram125_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0xa354a593a352a281a395a574a174a593a352a742a891a7914271a8412180a295a574a274a17482739253a7914271218032705287a194987385739173817380739753945354715371437182717031 box27919_10_gram125_run0_eq (box27919_10_gram125_run32_eq)

def box27919_10_gram125 : Tree 12 := .close 39 0xa354a593a352a281a395a574a174a593a352a742a891a7914271a8412180a295a574a274a17482739253a7914271218032705287a194987385739173817380739753945354715371437182717031
private theorem box27919_10_gram125_checked : box27919_10_gram125.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram123_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram125_run (by decide +kernel)

def box27919_10_gram123 : Tree 12 := .split 8 0x82734280327097838273807332717031 1 7 (-86665350417713) box27919_10_gram124 box27919_10_gram125
private theorem box27919_10_gram123_checked : box27919_10_gram123.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram119_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram123_run box27919_10_gram123_left_eq box27919_10_gram123_right_eq box27919_10_gram124_checked box27919_10_gram125_checked

def box27919_10_gram119 : Tree 12 := .split 3 0x321021733210 3 7 (75999894903459) box27919_10_gram120 box27919_10_gram123
private theorem box27919_10_gram119_checked : box27919_10_gram119.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram118_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram119_run box27919_10_gram119_left_eq box27919_10_gram119_right_eq box27919_10_gram120_checked box27919_10_gram123_checked

private theorem box27919_10_gram126_run : box27919_10_gram118_right.bind (run row27919Orientation.signs 0 0x0) = box27919_10_gram118_right :=
  run_from_zero row27919Orientation.signs 0 box27919_10_gram118_right

private def box27919_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram118_right 0 0 3 7 (75999894903459) false).map Grid.toRows)
private def box27919_10_gram126_left : Option (Grid 12) := box27919_10_gram126_leftRows.map Grid.ofRows
private theorem box27919_10_gram126_left_eq : splitChild? row27919Orientation.signs box27919_10_gram118_right 0 0 3 7 (75999894903459) false = box27919_10_gram126_left := by decide +kernel

private def box27919_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram118_right 0 0 3 7 (75999894903459) true).map Grid.toRows)
private def box27919_10_gram126_right : Option (Grid 12) := box27919_10_gram126_rightRows.map Grid.ofRows
private theorem box27919_10_gram126_right_eq : splitChild? row27919Orientation.signs box27919_10_gram118_right 0 0 3 7 (75999894903459) true = box27919_10_gram126_right := by decide +kernel

private def box27919_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram126_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_10_gram127_run0 : Option (Grid 12) := box27919_10_gram127_run0Rows.map Grid.ofRows
private theorem box27919_10_gram127_run0_eq : (box27919_10_gram126_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_10_gram127_run0 := by decide +kernel

private theorem box27919_10_gram127_run : box27919_10_gram126_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_10_gram127_run0 :=
  box27919_10_gram127_run0_eq

private def box27919_10_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram127_run0 0 0 1 7 (-75345417407993) false).map Grid.toRows)
private def box27919_10_gram127_left : Option (Grid 12) := box27919_10_gram127_leftRows.map Grid.ofRows
private theorem box27919_10_gram127_left_eq : splitChild? row27919Orientation.signs box27919_10_gram127_run0 0 0 1 7 (-75345417407993) false = box27919_10_gram127_left := by decide +kernel

private def box27919_10_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram127_run0 0 0 1 7 (-75345417407993) true).map Grid.toRows)
private def box27919_10_gram127_right : Option (Grid 12) := box27919_10_gram127_rightRows.map Grid.ofRows
private theorem box27919_10_gram127_right_eq : splitChild? row27919Orientation.signs box27919_10_gram127_run0 0 0 1 7 (-75345417407993) true = box27919_10_gram127_right := by decide +kernel

private def box27919_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram127_left.bind (run row27919Orientation.signs 24 0xa354a593a352a2312130a395a574a174a793a593a352a5745273a7913270a19491739753945354715371437132717031))).map Grid.toRows)
private def box27919_10_gram128_run0 : Option (Grid 12) := box27919_10_gram128_run0Rows.map Grid.ofRows
private theorem box27919_10_gram128_run0_eq : (box27919_10_gram127_left.bind (run row27919Orientation.signs 24 0xa354a593a352a2312130a395a574a174a793a593a352a5745273a7913270a19491739753945354715371437132717031)) = box27919_10_gram128_run0 := by decide +kernel

private theorem box27919_10_gram128_run : box27919_10_gram127_left.bind (run row27919Orientation.signs 24 0xa354a593a352a2312130a395a574a174a793a593a352a5745273a7913270a19491739753945354715371437132717031) = box27919_10_gram128_run0 :=
  box27919_10_gram128_run0_eq

def box27919_10_gram128 : Tree 12 := .close 24 0xa354a593a352a2312130a395a574a174a793a593a352a5745273a7913270a19491739753945354715371437132717031
private theorem box27919_10_gram128_checked : box27919_10_gram128.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram127_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram128_run (by decide +kernel)

private def box27919_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram127_right.bind (run row27919Orientation.signs 22 0x32a5a395a574a793a593a753a253a543a352a395a5745273a7913270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram129_run0 : Option (Grid 12) := box27919_10_gram129_run0Rows.map Grid.ofRows
private theorem box27919_10_gram129_run0_eq : (box27919_10_gram127_right.bind (run row27919Orientation.signs 22 0x32a5a395a574a793a593a753a253a543a352a395a5745273a7913270a1949173975394535471537143717031)) = box27919_10_gram129_run0 := by decide +kernel

private theorem box27919_10_gram129_run : box27919_10_gram127_right.bind (run row27919Orientation.signs 22 0x32a5a395a574a793a593a753a253a543a352a395a5745273a7913270a1949173975394535471537143717031) = box27919_10_gram129_run0 :=
  box27919_10_gram129_run0_eq

def box27919_10_gram129 : Tree 12 := .close 22 0x32a5a395a574a793a593a753a253a543a352a395a5745273a7913270a1949173975394535471537143717031
private theorem box27919_10_gram129_checked : box27919_10_gram129.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram127_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram129_run (by decide +kernel)

def box27919_10_gram127 : Tree 12 := .split 1 0x9783 1 7 (-75345417407993) box27919_10_gram128 box27919_10_gram129
private theorem box27919_10_gram127_checked : box27919_10_gram127.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram126_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram127_run box27919_10_gram127_left_eq box27919_10_gram127_right_eq box27919_10_gram128_checked box27919_10_gram129_checked

private def box27919_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram126_right.bind (run row27919Orientation.signs 6 0x327097839873975353717031))).map Grid.toRows)
private def box27919_10_gram130_run0 : Option (Grid 12) := box27919_10_gram130_run0Rows.map Grid.ofRows
private theorem box27919_10_gram130_run0_eq : (box27919_10_gram126_right.bind (run row27919Orientation.signs 6 0x327097839873975353717031)) = box27919_10_gram130_run0 := by decide +kernel

private theorem box27919_10_gram130_run : box27919_10_gram126_right.bind (run row27919Orientation.signs 6 0x327097839873975353717031) = box27919_10_gram130_run0 :=
  box27919_10_gram130_run0_eq

private def box27919_10_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram130_run0 0 0 1 7 (-75345417407993) false).map Grid.toRows)
private def box27919_10_gram130_left : Option (Grid 12) := box27919_10_gram130_leftRows.map Grid.ofRows
private theorem box27919_10_gram130_left_eq : splitChild? row27919Orientation.signs box27919_10_gram130_run0 0 0 1 7 (-75345417407993) false = box27919_10_gram130_left := by decide +kernel

private def box27919_10_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram130_run0 0 0 1 7 (-75345417407993) true).map Grid.toRows)
private def box27919_10_gram130_right : Option (Grid 12) := box27919_10_gram130_rightRows.map Grid.ofRows
private theorem box27919_10_gram130_right_eq : splitChild? row27919Orientation.signs box27919_10_gram130_run0 0 0 1 7 (-75345417407993) true = box27919_10_gram130_right := by decide +kernel

private def box27919_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram130_left.bind (run row27919Orientation.signs 31 0xa354a593a352a395a295a574a593a352a791a295a574a274a17452739253a791423121803270a19482735273917380739753945354715371437132717031))).map Grid.toRows)
private def box27919_10_gram131_run0 : Option (Grid 12) := box27919_10_gram131_run0Rows.map Grid.ofRows
private theorem box27919_10_gram131_run0_eq : (box27919_10_gram130_left.bind (run row27919Orientation.signs 31 0xa354a593a352a395a295a574a593a352a791a295a574a274a17452739253a791423121803270a19482735273917380739753945354715371437132717031)) = box27919_10_gram131_run0 := by decide +kernel

private theorem box27919_10_gram131_run : box27919_10_gram130_left.bind (run row27919Orientation.signs 31 0xa354a593a352a395a295a574a593a352a791a295a574a274a17452739253a791423121803270a19482735273917380739753945354715371437132717031) = box27919_10_gram131_run0 :=
  box27919_10_gram131_run0_eq

def box27919_10_gram131 : Tree 12 := .close 31 0xa354a593a352a395a295a574a593a352a791a295a574a274a17452739253a791423121803270a19482735273917380739753945354715371437132717031
private theorem box27919_10_gram131_checked : box27919_10_gram131.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram130_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram131_run (by decide +kernel)

private def box27919_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram130_right.bind (run row27919Orientation.signs 21 0x32a5a395a574a793a593a753a253a543a352a395a5745273a7913270a194917394535471537143717031))).map Grid.toRows)
private def box27919_10_gram132_run0 : Option (Grid 12) := box27919_10_gram132_run0Rows.map Grid.ofRows
private theorem box27919_10_gram132_run0_eq : (box27919_10_gram130_right.bind (run row27919Orientation.signs 21 0x32a5a395a574a793a593a753a253a543a352a395a5745273a7913270a194917394535471537143717031)) = box27919_10_gram132_run0 := by decide +kernel

private theorem box27919_10_gram132_run : box27919_10_gram130_right.bind (run row27919Orientation.signs 21 0x32a5a395a574a793a593a753a253a543a352a395a5745273a7913270a194917394535471537143717031) = box27919_10_gram132_run0 :=
  box27919_10_gram132_run0_eq

def box27919_10_gram132 : Tree 12 := .close 21 0x32a5a395a574a793a593a753a253a543a352a395a5745273a7913270a194917394535471537143717031
private theorem box27919_10_gram132_checked : box27919_10_gram132.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram130_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram132_run (by decide +kernel)

def box27919_10_gram130 : Tree 12 := .split 6 0x327097839873975353717031 1 7 (-75345417407993) box27919_10_gram131 box27919_10_gram132
private theorem box27919_10_gram130_checked : box27919_10_gram130.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram126_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram130_run box27919_10_gram130_left_eq box27919_10_gram130_right_eq box27919_10_gram131_checked box27919_10_gram132_checked

def box27919_10_gram126 : Tree 12 := .split 0 0x0 3 7 (75999894903459) box27919_10_gram127 box27919_10_gram130
private theorem box27919_10_gram126_checked : box27919_10_gram126.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram118_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram126_run box27919_10_gram126_left_eq box27919_10_gram126_right_eq box27919_10_gram127_checked box27919_10_gram130_checked

def box27919_10_gram118 : Tree 12 := .split 7 0x9875437597838573985397535371 1 7 (-81005383912853) box27919_10_gram119 box27919_10_gram126
private theorem box27919_10_gram118_checked : box27919_10_gram118.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram117_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram118_run box27919_10_gram118_left_eq box27919_10_gram118_right_eq box27919_10_gram119_checked box27919_10_gram126_checked

private def box27919_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram117_right.bind (run row27919Orientation.signs 11 0x43503210502121303210987597838573975353713271))).map Grid.toRows)
private def box27919_10_gram133_run0 : Option (Grid 12) := box27919_10_gram133_run0Rows.map Grid.ofRows
private theorem box27919_10_gram133_run0_eq : (box27919_10_gram117_right.bind (run row27919Orientation.signs 11 0x43503210502121303210987597838573975353713271)) = box27919_10_gram133_run0 := by decide +kernel

private theorem box27919_10_gram133_run : box27919_10_gram117_right.bind (run row27919Orientation.signs 11 0x43503210502121303210987597838573975353713271) = box27919_10_gram133_run0 :=
  box27919_10_gram133_run0_eq

private def box27919_10_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram133_run0 0 0 1 7 (-81005383912853) false).map Grid.toRows)
private def box27919_10_gram133_left : Option (Grid 12) := box27919_10_gram133_leftRows.map Grid.ofRows
private theorem box27919_10_gram133_left_eq : splitChild? row27919Orientation.signs box27919_10_gram133_run0 0 0 1 7 (-81005383912853) false = box27919_10_gram133_left := by decide +kernel

private def box27919_10_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram133_run0 0 0 1 7 (-81005383912853) true).map Grid.toRows)
private def box27919_10_gram133_right : Option (Grid 12) := box27919_10_gram133_rightRows.map Grid.ofRows
private theorem box27919_10_gram133_right_eq : splitChild? row27919Orientation.signs box27919_10_gram133_run0 0 0 1 7 (-81005383912853) true = box27919_10_gram133_right := by decide +kernel

private def box27919_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram133_left.bind (run row27919Orientation.signs 3 0x425343718271))).map Grid.toRows)
private def box27919_10_gram134_run0 : Option (Grid 12) := box27919_10_gram134_run0Rows.map Grid.ofRows
private theorem box27919_10_gram134_run0_eq : (box27919_10_gram133_left.bind (run row27919Orientation.signs 3 0x425343718271)) = box27919_10_gram134_run0 := by decide +kernel

private theorem box27919_10_gram134_run : box27919_10_gram133_left.bind (run row27919Orientation.signs 3 0x425343718271) = box27919_10_gram134_run0 :=
  box27919_10_gram134_run0_eq

private def box27919_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram134_run0 0 0 3 7 (87465267356617) false).map Grid.toRows)
private def box27919_10_gram134_left : Option (Grid 12) := box27919_10_gram134_leftRows.map Grid.ofRows
private theorem box27919_10_gram134_left_eq : splitChild? row27919Orientation.signs box27919_10_gram134_run0 0 0 3 7 (87465267356617) false = box27919_10_gram134_left := by decide +kernel

private def box27919_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram134_run0 0 0 3 7 (87465267356617) true).map Grid.toRows)
private def box27919_10_gram134_right : Option (Grid 12) := box27919_10_gram134_rightRows.map Grid.ofRows
private theorem box27919_10_gram134_right_eq : splitChild? row27919Orientation.signs box27919_10_gram134_run0 0 0 3 7 (87465267356617) true = box27919_10_gram134_right := by decide +kernel

private def box27919_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram134_left.bind (run row27919Orientation.signs 6 0x321021809783827380737031))).map Grid.toRows)
private def box27919_10_gram135_run0 : Option (Grid 12) := box27919_10_gram135_run0Rows.map Grid.ofRows
private theorem box27919_10_gram135_run0_eq : (box27919_10_gram134_left.bind (run row27919Orientation.signs 6 0x321021809783827380737031)) = box27919_10_gram135_run0 := by decide +kernel

private theorem box27919_10_gram135_run : box27919_10_gram134_left.bind (run row27919Orientation.signs 6 0x321021809783827380737031) = box27919_10_gram135_run0 :=
  box27919_10_gram135_run0_eq

private def box27919_10_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram135_run0 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27919_10_gram135_left : Option (Grid 12) := box27919_10_gram135_leftRows.map Grid.ofRows
private theorem box27919_10_gram135_left_eq : splitChild? row27919Orientation.signs box27919_10_gram135_run0 0 0 1 7 (-86665350417713) false = box27919_10_gram135_left := by decide +kernel

private def box27919_10_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram135_run0 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27919_10_gram135_right : Option (Grid 12) := box27919_10_gram135_rightRows.map Grid.ofRows
private theorem box27919_10_gram135_right_eq : splitChild? row27919Orientation.signs box27919_10_gram135_run0 0 0 1 7 (-86665350417713) true = box27919_10_gram135_right := by decide +kernel

private def box27919_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram135_left.bind (run row27919Orientation.signs 32 0x21a8a2b6ba84a174a893a793a352b281a590a8403210ba86a395b475b175a5748273a062a842a742a791a291b7818271427121303210b1756084a174a7918471403150212130a8b95287b785a19498738573927391738173907380735073975394539253547153714371827132717031))).map Grid.toRows)
private def box27919_10_gram136_run0 : Option (Grid 12) := box27919_10_gram136_run0Rows.map Grid.ofRows
private theorem box27919_10_gram136_run0_eq : (box27919_10_gram135_left.bind (run row27919Orientation.signs 32 0x21a8a2b6ba84a174a893a793a352b281a590a8403210ba86a395b475b175a5748273a062a842a742a791a291b7818271427121303210b1756084a174a7918471403150212130a8b95287b785a19498738573927391738173907380735073975394539253547153714371827132717031)) = box27919_10_gram136_run0 := by decide +kernel

private def box27919_10_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram136_run0.bind (run row27919Orientation.signs 24 0x21a8a2b6ba84a174a893a793a352b281a590a8403210ba86a395b475b175a5748273a062a842a742a791a291b7818271))).map Grid.toRows)
private def box27919_10_gram136_run32 : Option (Grid 12) := box27919_10_gram136_run32Rows.map Grid.ofRows
private theorem box27919_10_gram136_run32_eq : (box27919_10_gram136_run0.bind (run row27919Orientation.signs 24 0x21a8a2b6ba84a174a893a793a352b281a590a8403210ba86a395b475b175a5748273a062a842a742a791a291b7818271)) = box27919_10_gram136_run32 := by decide +kernel

private theorem box27919_10_gram136_run : box27919_10_gram135_left.bind (run row27919Orientation.signs 56 0x21a8a2b6ba84a174a893a793a352b281a590a8403210ba86a395b475b175a5748273a062a842a742a791a291b7818271427121303210b1756084a174a7918471403150212130a8b95287b785a19498738573927391738173907380735073975394539253547153714371827132717031) = box27919_10_gram136_run32 :=
  run_from_eq row27919Orientation.signs 32 24 0x21a8a2b6ba84a174a893a793a352b281a590a8403210ba86a395b475b175a5748273a062a842a742a791a291b7818271427121303210b1756084a174a7918471403150212130a8b95287b785a19498738573927391738173907380735073975394539253547153714371827132717031 box27919_10_gram136_run0_eq (box27919_10_gram136_run32_eq)

def box27919_10_gram136 : Tree 12 := .close 56 0x21a8a2b6ba84a174a893a793a352b281a590a8403210ba86a395b475b175a5748273a062a842a742a791a291b7818271427121303210b1756084a174a7918471403150212130a8b95287b785a19498738573927391738173907380735073975394539253547153714371827132717031
private theorem box27919_10_gram136_checked : box27919_10_gram136.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram135_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram136_run (by decide +kernel)

private def box27919_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram135_right.bind (run row27919Orientation.signs 32 0xa074a754a793a592a0927092a062a352a28160818271a890213061a8329792a5a095a174a893a793a593a543a062a352a395a295a3946184a574a274927361526052a7914271a0419431403132705287a19498738573917381739073807350739753945392535471537143717031))).map Grid.toRows)
private def box27919_10_gram137_run0 : Option (Grid 12) := box27919_10_gram137_run0Rows.map Grid.ofRows
private theorem box27919_10_gram137_run0_eq : (box27919_10_gram135_right.bind (run row27919Orientation.signs 32 0xa074a754a793a592a0927092a062a352a28160818271a890213061a8329792a5a095a174a893a793a593a543a062a352a395a295a3946184a574a274927361526052a7914271a0419431403132705287a19498738573917381739073807350739753945392535471537143717031)) = box27919_10_gram137_run0 := by decide +kernel

private def box27919_10_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram137_run0.bind (run row27919Orientation.signs 23 0xa074a754a793a592a0927092a062a352a28160818271a890213061a8329792a5a095a174a893a793a593a543a062))).map Grid.toRows)
private def box27919_10_gram137_run32 : Option (Grid 12) := box27919_10_gram137_run32Rows.map Grid.ofRows
private theorem box27919_10_gram137_run32_eq : (box27919_10_gram137_run0.bind (run row27919Orientation.signs 23 0xa074a754a793a592a0927092a062a352a28160818271a890213061a8329792a5a095a174a893a793a593a543a062)) = box27919_10_gram137_run32 := by decide +kernel

private theorem box27919_10_gram137_run : box27919_10_gram135_right.bind (run row27919Orientation.signs 55 0xa074a754a793a592a0927092a062a352a28160818271a890213061a8329792a5a095a174a893a793a593a543a062a352a395a295a3946184a574a274927361526052a7914271a0419431403132705287a19498738573917381739073807350739753945392535471537143717031) = box27919_10_gram137_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0xa074a754a793a592a0927092a062a352a28160818271a890213061a8329792a5a095a174a893a793a593a543a062a352a395a295a3946184a574a274927361526052a7914271a0419431403132705287a19498738573917381739073807350739753945392535471537143717031 box27919_10_gram137_run0_eq (box27919_10_gram137_run32_eq)

def box27919_10_gram137 : Tree 12 := .close 55 0xa074a754a793a592a0927092a062a352a28160818271a890213061a8329792a5a095a174a893a793a593a543a062a352a395a295a3946184a574a274927361526052a7914271a0419431403132705287a19498738573917381739073807350739753945392535471537143717031
private theorem box27919_10_gram137_checked : box27919_10_gram137.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram135_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram137_run (by decide +kernel)

def box27919_10_gram135 : Tree 12 := .split 6 0x321021809783827380737031 1 7 (-86665350417713) box27919_10_gram136 box27919_10_gram137
private theorem box27919_10_gram135_checked : box27919_10_gram135.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram134_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram135_run box27919_10_gram135_left_eq box27919_10_gram135_right_eq box27919_10_gram136_checked box27919_10_gram137_checked

private def box27919_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram134_right.bind (run row27919Orientation.signs 27 0xb753b3978273b7533210b397b753213032102130321021303210b39795739173b75340312130b7859783857381739753537143713271))).map Grid.toRows)
private def box27919_10_gram138_run0 : Option (Grid 12) := box27919_10_gram138_run0Rows.map Grid.ofRows
private theorem box27919_10_gram138_run0_eq : (box27919_10_gram134_right.bind (run row27919Orientation.signs 27 0xb753b3978273b7533210b397b753213032102130321021303210b39795739173b75340312130b7859783857381739753537143713271)) = box27919_10_gram138_run0 := by decide +kernel

private theorem box27919_10_gram138_run : box27919_10_gram134_right.bind (run row27919Orientation.signs 27 0xb753b3978273b7533210b397b753213032102130321021303210b39795739173b75340312130b7859783857381739753537143713271) = box27919_10_gram138_run0 :=
  box27919_10_gram138_run0_eq

private def box27919_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram138_run0 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27919_10_gram138_left : Option (Grid 12) := box27919_10_gram138_leftRows.map Grid.ofRows
private theorem box27919_10_gram138_left_eq : splitChild? row27919Orientation.signs box27919_10_gram138_run0 0 0 1 7 (-86665350417713) false = box27919_10_gram138_left := by decide +kernel

private def box27919_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram138_run0 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27919_10_gram138_right : Option (Grid 12) := box27919_10_gram138_rightRows.map Grid.ofRows
private theorem box27919_10_gram138_right_eq : splitChild? row27919Orientation.signs box27919_10_gram138_run0 0 0 1 7 (-86665350417713) true = box27919_10_gram138_right := by decide +kernel

private def box27919_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram138_left.bind (run row27919Orientation.signs 32 0x51a4a574a174a793a593a193a352a5903210a395a295a574a062a742a791a29152714271a041403150212130a194608492739173907380739753945392535043847154715371437132717031))).map Grid.toRows)
private def box27919_10_gram139_run0 : Option (Grid 12) := box27919_10_gram139_run0Rows.map Grid.ofRows
private theorem box27919_10_gram139_run0_eq : (box27919_10_gram138_left.bind (run row27919Orientation.signs 32 0x51a4a574a174a793a593a193a352a5903210a395a295a574a062a742a791a29152714271a041403150212130a194608492739173907380739753945392535043847154715371437132717031)) = box27919_10_gram139_run0 := by decide +kernel

private def box27919_10_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram139_run0.bind (run row27919Orientation.signs 6 0x51a4a574a174a793a593a193))).map Grid.toRows)
private def box27919_10_gram139_run32 : Option (Grid 12) := box27919_10_gram139_run32Rows.map Grid.ofRows
private theorem box27919_10_gram139_run32_eq : (box27919_10_gram139_run0.bind (run row27919Orientation.signs 6 0x51a4a574a174a793a593a193)) = box27919_10_gram139_run32 := by decide +kernel

private theorem box27919_10_gram139_run : box27919_10_gram138_left.bind (run row27919Orientation.signs 38 0x51a4a574a174a793a593a193a352a5903210a395a295a574a062a742a791a29152714271a041403150212130a194608492739173907380739753945392535043847154715371437132717031) = box27919_10_gram139_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0x51a4a574a174a793a593a193a352a5903210a395a295a574a062a742a791a29152714271a041403150212130a194608492739173907380739753945392535043847154715371437132717031 box27919_10_gram139_run0_eq (box27919_10_gram139_run32_eq)

def box27919_10_gram139 : Tree 12 := .close 38 0x51a4a574a174a793a593a193a352a5903210a395a295a574a062a742a791a29152714271a041403150212130a194608492739173907380739753945392535043847154715371437132717031
private theorem box27919_10_gram139_checked : box27919_10_gram139.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram138_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram139_run (by decide +kernel)

private def box27919_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram138_right.bind (run row27919Orientation.signs 32 0x21a9a2b692a5ba84a174a893a793a593a193a543a862a352b281a281a890a8b9ba86a395a095b475b175a574a174b753a062a842a742a791a2918471a041a8b9b397b785a1946084987385739273917381739073807397539453925394718471547153714371527142717031))).map Grid.toRows)
private def box27919_10_gram140_run0 : Option (Grid 12) := box27919_10_gram140_run0Rows.map Grid.ofRows
private theorem box27919_10_gram140_run0_eq : (box27919_10_gram138_right.bind (run row27919Orientation.signs 32 0x21a9a2b692a5ba84a174a893a793a593a193a543a862a352b281a281a890a8b9ba86a395a095b475b175a574a174b753a062a842a742a791a2918471a041a8b9b397b785a1946084987385739273917381739073807397539453925394718471547153714371527142717031)) = box27919_10_gram140_run0 := by decide +kernel

private def box27919_10_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram140_run0.bind (run row27919Orientation.signs 22 0x21a9a2b692a5ba84a174a893a793a593a193a543a862a352b281a281a890a8b9ba86a395a095b475b175a574))).map Grid.toRows)
private def box27919_10_gram140_run32 : Option (Grid 12) := box27919_10_gram140_run32Rows.map Grid.ofRows
private theorem box27919_10_gram140_run32_eq : (box27919_10_gram140_run0.bind (run row27919Orientation.signs 22 0x21a9a2b692a5ba84a174a893a793a593a193a543a862a352b281a281a890a8b9ba86a395a095b475b175a574)) = box27919_10_gram140_run32 := by decide +kernel

private theorem box27919_10_gram140_run : box27919_10_gram138_right.bind (run row27919Orientation.signs 54 0x21a9a2b692a5ba84a174a893a793a593a193a543a862a352b281a281a890a8b9ba86a395a095b475b175a574a174b753a062a842a742a791a2918471a041a8b9b397b785a1946084987385739273917381739073807397539453925394718471547153714371527142717031) = box27919_10_gram140_run32 :=
  run_from_eq row27919Orientation.signs 32 22 0x21a9a2b692a5ba84a174a893a793a593a193a543a862a352b281a281a890a8b9ba86a395a095b475b175a574a174b753a062a842a742a791a2918471a041a8b9b397b785a1946084987385739273917381739073807397539453925394718471547153714371527142717031 box27919_10_gram140_run0_eq (box27919_10_gram140_run32_eq)

def box27919_10_gram140 : Tree 12 := .close 54 0x21a9a2b692a5ba84a174a893a793a593a193a543a862a352b281a281a890a8b9ba86a395a095b475b175a574a174b753a062a842a742a791a2918471a041a8b9b397b785a1946084987385739273917381739073807397539453925394718471547153714371527142717031
private theorem box27919_10_gram140_checked : box27919_10_gram140.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram138_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram140_run (by decide +kernel)

def box27919_10_gram138 : Tree 12 := .split 27 0xb753b3978273b7533210b397b753213032102130321021303210b39795739173b75340312130b7859783857381739753537143713271 1 7 (-86665350417713) box27919_10_gram139 box27919_10_gram140
private theorem box27919_10_gram138_checked : box27919_10_gram138.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram134_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram138_run box27919_10_gram138_left_eq box27919_10_gram138_right_eq box27919_10_gram139_checked box27919_10_gram140_checked

def box27919_10_gram134 : Tree 12 := .split 3 0x425343718271 3 7 (87465267356617) box27919_10_gram135 box27919_10_gram138
private theorem box27919_10_gram134_checked : box27919_10_gram134.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram133_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram134_run box27919_10_gram134_left_eq box27919_10_gram134_right_eq box27919_10_gram135_checked box27919_10_gram138_checked

private def box27919_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram133_right.bind (run row27919Orientation.signs 3 0x425354714371))).map Grid.toRows)
private def box27919_10_gram141_run0 : Option (Grid 12) := box27919_10_gram141_run0Rows.map Grid.ofRows
private theorem box27919_10_gram141_run0_eq : (box27919_10_gram133_right.bind (run row27919Orientation.signs 3 0x425354714371)) = box27919_10_gram141_run0 := by decide +kernel

private theorem box27919_10_gram141_run : box27919_10_gram133_right.bind (run row27919Orientation.signs 3 0x425354714371) = box27919_10_gram141_run0 :=
  box27919_10_gram141_run0_eq

private def box27919_10_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram141_run0 0 0 3 7 (87465267356617) false).map Grid.toRows)
private def box27919_10_gram141_left : Option (Grid 12) := box27919_10_gram141_leftRows.map Grid.ofRows
private theorem box27919_10_gram141_left_eq : splitChild? row27919Orientation.signs box27919_10_gram141_run0 0 0 3 7 (87465267356617) false = box27919_10_gram141_left := by decide +kernel

private def box27919_10_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram141_run0 0 0 3 7 (87465267356617) true).map Grid.toRows)
private def box27919_10_gram141_right : Option (Grid 12) := box27919_10_gram141_rightRows.map Grid.ofRows
private theorem box27919_10_gram141_right_eq : splitChild? row27919Orientation.signs box27919_10_gram141_run0 0 0 3 7 (87465267356617) true = box27919_10_gram141_right := by decide +kernel

private def box27919_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram141_left.bind (run row27919Orientation.signs 5 0x82739173978397535371))).map Grid.toRows)
private def box27919_10_gram142_run0 : Option (Grid 12) := box27919_10_gram142_run0Rows.map Grid.ofRows
private theorem box27919_10_gram142_run0_eq : (box27919_10_gram141_left.bind (run row27919Orientation.signs 5 0x82739173978397535371)) = box27919_10_gram142_run0 := by decide +kernel

private theorem box27919_10_gram142_run : box27919_10_gram141_left.bind (run row27919Orientation.signs 5 0x82739173978397535371) = box27919_10_gram142_run0 :=
  box27919_10_gram142_run0_eq

private def box27919_10_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram142_run0 0 0 1 7 (-75345417407993) false).map Grid.toRows)
private def box27919_10_gram142_left : Option (Grid 12) := box27919_10_gram142_leftRows.map Grid.ofRows
private theorem box27919_10_gram142_left_eq : splitChild? row27919Orientation.signs box27919_10_gram142_run0 0 0 1 7 (-75345417407993) false = box27919_10_gram142_left := by decide +kernel

private def box27919_10_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram142_run0 0 0 1 7 (-75345417407993) true).map Grid.toRows)
private def box27919_10_gram142_right : Option (Grid 12) := box27919_10_gram142_rightRows.map Grid.ofRows
private theorem box27919_10_gram142_right_eq : splitChild? row27919Orientation.signs box27919_10_gram142_run0 0 0 1 7 (-75345417407993) true = box27919_10_gram142_right := by decide +kernel

private def box27919_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram142_left.bind (run row27919Orientation.signs 32 0x321021a9329792a5a574a174a793a593a193a753a543a3522180a395a295a574a274927382735273a791427132702130a19491738073975394539253947154715371437132717031))).map Grid.toRows)
private def box27919_10_gram143_run0 : Option (Grid 12) := box27919_10_gram143_run0Rows.map Grid.ofRows
private theorem box27919_10_gram143_run0_eq : (box27919_10_gram142_left.bind (run row27919Orientation.signs 32 0x321021a9329792a5a574a174a793a593a193a753a543a3522180a395a295a574a274927382735273a791427132702130a19491738073975394539253947154715371437132717031)) = box27919_10_gram143_run0 := by decide +kernel

private def box27919_10_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram143_run0.bind (run row27919Orientation.signs 4 0x321021a9329792a5))).map Grid.toRows)
private def box27919_10_gram143_run32 : Option (Grid 12) := box27919_10_gram143_run32Rows.map Grid.ofRows
private theorem box27919_10_gram143_run32_eq : (box27919_10_gram143_run0.bind (run row27919Orientation.signs 4 0x321021a9329792a5)) = box27919_10_gram143_run32 := by decide +kernel

private theorem box27919_10_gram143_run : box27919_10_gram142_left.bind (run row27919Orientation.signs 36 0x321021a9329792a5a574a174a793a593a193a753a543a3522180a395a295a574a274927382735273a791427132702130a19491738073975394539253947154715371437132717031) = box27919_10_gram143_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x321021a9329792a5a574a174a793a593a193a753a543a3522180a395a295a574a274927382735273a791427132702130a19491738073975394539253947154715371437132717031 box27919_10_gram143_run0_eq (box27919_10_gram143_run32_eq)

def box27919_10_gram143 : Tree 12 := .close 36 0x321021a9329792a5a574a174a793a593a193a753a543a3522180a395a295a574a274927382735273a791427132702130a19491738073975394539253947154715371437132717031
private theorem box27919_10_gram143_checked : box27919_10_gram143.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram142_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram143_run (by decide +kernel)

private def box27919_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram142_right.bind (run row27919Orientation.signs 29 0x32a5a395a574a274a793a593a753a543a352a395a295a574a2745273a7914271218092703270a194917390738073945392535471537143717031))).map Grid.toRows)
private def box27919_10_gram144_run0 : Option (Grid 12) := box27919_10_gram144_run0Rows.map Grid.ofRows
private theorem box27919_10_gram144_run0_eq : (box27919_10_gram142_right.bind (run row27919Orientation.signs 29 0x32a5a395a574a274a793a593a753a543a352a395a295a574a2745273a7914271218092703270a194917390738073945392535471537143717031)) = box27919_10_gram144_run0 := by decide +kernel

private theorem box27919_10_gram144_run : box27919_10_gram142_right.bind (run row27919Orientation.signs 29 0x32a5a395a574a274a793a593a753a543a352a395a295a574a2745273a7914271218092703270a194917390738073945392535471537143717031) = box27919_10_gram144_run0 :=
  box27919_10_gram144_run0_eq

def box27919_10_gram144 : Tree 12 := .close 29 0x32a5a395a574a274a793a593a753a543a352a395a295a574a2745273a7914271218092703270a194917390738073945392535471537143717031
private theorem box27919_10_gram144_checked : box27919_10_gram144.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram142_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram144_run (by decide +kernel)

def box27919_10_gram142 : Tree 12 := .split 5 0x82739173978397535371 1 7 (-75345417407993) box27919_10_gram143 box27919_10_gram144
private theorem box27919_10_gram142_checked : box27919_10_gram142.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram141_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram142_run box27919_10_gram142_left_eq box27919_10_gram142_right_eq box27919_10_gram143_checked box27919_10_gram144_checked

private def box27919_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram141_right.bind (run row27919Orientation.signs 32 0x90a49073a072a281974194a0a890a790a740a174a793a043a062a352a281608161a8a395a574a174a543a852a352a891a79182712180a840a395a095a574a274a174a79182714271a0412180a174a791a1948271218061b894756184957391739073847140313270509752879783987385738273817380739753537143717031))).map Grid.toRows)
private def box27919_10_gram145_run0 : Option (Grid 12) := box27919_10_gram145_run0Rows.map Grid.ofRows
private theorem box27919_10_gram145_run0_eq : (box27919_10_gram141_right.bind (run row27919Orientation.signs 32 0x90a49073a072a281974194a0a890a790a740a174a793a043a062a352a281608161a8a395a574a174a543a852a352a891a79182712180a840a395a095a574a274a174a79182714271a0412180a174a791a1948271218061b894756184957391739073847140313270509752879783987385738273817380739753537143717031)) = box27919_10_gram145_run0 := by decide +kernel

private def box27919_10_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram145_run0.bind (run row27919Orientation.signs 32 0x90a49073a072a281974194a0a890a790a740a174a793a043a062a352a281608161a8a395a574a174a543a852a352a891a79182712180a840a395a095a574a274))).map Grid.toRows)
private def box27919_10_gram145_run32 : Option (Grid 12) := box27919_10_gram145_run32Rows.map Grid.ofRows
private theorem box27919_10_gram145_run32_eq : (box27919_10_gram145_run0.bind (run row27919Orientation.signs 32 0x90a49073a072a281974194a0a890a790a740a174a793a043a062a352a281608161a8a395a574a174a543a852a352a891a79182712180a840a395a095a574a274)) = box27919_10_gram145_run32 := by decide +kernel

private theorem box27919_10_gram145_run : box27919_10_gram141_right.bind (run row27919Orientation.signs 64 0x90a49073a072a281974194a0a890a790a740a174a793a043a062a352a281608161a8a395a574a174a543a852a352a891a79182712180a840a395a095a574a274a174a79182714271a0412180a174a791a1948271218061b894756184957391739073847140313270509752879783987385738273817380739753537143717031) = box27919_10_gram145_run32 :=
  run_from_eq row27919Orientation.signs 32 32 0x90a49073a072a281974194a0a890a790a740a174a793a043a062a352a281608161a8a395a574a174a543a852a352a891a79182712180a840a395a095a574a274a174a79182714271a0412180a174a791a1948271218061b894756184957391739073847140313270509752879783987385738273817380739753537143717031 box27919_10_gram145_run0_eq (box27919_10_gram145_run32_eq)

def box27919_10_gram145 : Tree 12 := .close 64 0x90a49073a072a281974194a0a890a790a740a174a793a043a062a352a281608161a8a395a574a174a543a852a352a891a79182712180a840a395a095a574a274a174a79182714271a0412180a174a791a1948271218061b894756184957391739073847140313270509752879783987385738273817380739753537143717031
private theorem box27919_10_gram145_checked : box27919_10_gram145.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram141_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram145_run (by decide +kernel)

def box27919_10_gram141 : Tree 12 := .split 3 0x425354714371 3 7 (87465267356617) box27919_10_gram142 box27919_10_gram145
private theorem box27919_10_gram141_checked : box27919_10_gram141.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram133_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram141_run box27919_10_gram141_left_eq box27919_10_gram141_right_eq box27919_10_gram142_checked box27919_10_gram145_checked

def box27919_10_gram133 : Tree 12 := .split 11 0x43503210502121303210987597838573975353713271 1 7 (-81005383912853) box27919_10_gram134 box27919_10_gram141
private theorem box27919_10_gram133_checked : box27919_10_gram133.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram117_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram133_run box27919_10_gram133_left_eq box27919_10_gram133_right_eq box27919_10_gram134_checked box27919_10_gram141_checked

def box27919_10_gram117 : Tree 12 := .split 2 0x85415471 3 7 (81732581130038) box27919_10_gram118 box27919_10_gram133
theorem box27919_10_gram117_checked : box27919_10_gram117.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram101_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram117_run box27919_10_gram117_left_eq box27919_10_gram117_right_eq box27919_10_gram118_checked box27919_10_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
