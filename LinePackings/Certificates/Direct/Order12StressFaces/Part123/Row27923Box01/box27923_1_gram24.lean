module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box01.Bounds

/-! # Gram checks for row 27923 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27923_1_gram24_run : box27923_1_gram4_right.bind (run row27923Orientation.signs 0 0x0) = box27923_1_gram4_right :=
  run_from_zero row27923Orientation.signs 0 box27923_1_gram4_right

private def box27923_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram4_right 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27923_1_gram24_left : Option (Grid 12) := box27923_1_gram24_leftRows.map Grid.ofRows
private theorem box27923_1_gram24_left_eq : splitChild? row27923Orientation.signs box27923_1_gram4_right 0 0 1 7 (-62142239410325) false = box27923_1_gram24_left := by decide +kernel

private def box27923_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram4_right 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27923_1_gram24_right : Option (Grid 12) := box27923_1_gram24_rightRows.map Grid.ofRows
private theorem box27923_1_gram24_right_eq : splitChild? row27923Orientation.signs box27923_1_gram4_right 0 0 1 7 (-62142239410325) true = box27923_1_gram24_right := by decide +kernel

private def box27923_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram24_left.bind (run row27923Orientation.signs 14 0x42819572703232109283827373212130321021303210213082713271))).map Grid.toRows)
private def box27923_1_gram25_run0 : Option (Grid 12) := box27923_1_gram25_run0Rows.map Grid.ofRows
private theorem box27923_1_gram25_run0_eq : (box27923_1_gram24_left.bind (run row27923Orientation.signs 14 0x42819572703232109283827373212130321021303210213082713271)) = box27923_1_gram25_run0 := by decide +kernel

private theorem box27923_1_gram25_run : box27923_1_gram24_left.bind (run row27923Orientation.signs 14 0x42819572703232109283827373212130321021303210213082713271) = box27923_1_gram25_run0 :=
  box27923_1_gram25_run0_eq

private def box27923_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram25_run0 0 0 1 7 (-83234202897733) false).map Grid.toRows)
private def box27923_1_gram25_left : Option (Grid 12) := box27923_1_gram25_leftRows.map Grid.ofRows
private theorem box27923_1_gram25_left_eq : splitChild? row27923Orientation.signs box27923_1_gram25_run0 0 0 1 7 (-83234202897733) false = box27923_1_gram25_left := by decide +kernel

private def box27923_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram25_run0 0 0 1 7 (-83234202897733) true).map Grid.toRows)
private def box27923_1_gram25_right : Option (Grid 12) := box27923_1_gram25_rightRows.map Grid.ofRows
private theorem box27923_1_gram25_right_eq : splitChild? row27923Orientation.signs box27923_1_gram25_run0 0 0 1 7 (-83234202897733) true = box27923_1_gram25_right := by decide +kernel

private def box27923_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram25_left.bind (run row27923Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27923_1_gram26_run0 : Option (Grid 12) := box27923_1_gram26_run0Rows.map Grid.ofRows
private theorem box27923_1_gram26_run0_eq : (box27923_1_gram25_left.bind (run row27923Orientation.signs 1 0x3271)) = box27923_1_gram26_run0 := by decide +kernel

private theorem box27923_1_gram26_run : box27923_1_gram25_left.bind (run row27923Orientation.signs 1 0x3271) = box27923_1_gram26_run0 :=
  box27923_1_gram26_run0_eq

def box27923_1_gram26 : Tree 12 := .close 1 0x3271
private theorem box27923_1_gram26_checked : box27923_1_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box27923_1_gram26_run (by decide +kernel)

private def box27923_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram25_right.bind (run row27923Orientation.signs 7 0x9540948080735043547143717031))).map Grid.toRows)
private def box27923_1_gram27_run0 : Option (Grid 12) := box27923_1_gram27_run0Rows.map Grid.ofRows
private theorem box27923_1_gram27_run0_eq : (box27923_1_gram25_right.bind (run row27923Orientation.signs 7 0x9540948080735043547143717031)) = box27923_1_gram27_run0 := by decide +kernel

private theorem box27923_1_gram27_run : box27923_1_gram25_right.bind (run row27923Orientation.signs 7 0x9540948080735043547143717031) = box27923_1_gram27_run0 :=
  box27923_1_gram27_run0_eq

private def box27923_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram27_run0 0 0 3 7 (131622709821634) false).map Grid.toRows)
private def box27923_1_gram27_left : Option (Grid 12) := box27923_1_gram27_leftRows.map Grid.ofRows
private theorem box27923_1_gram27_left_eq : splitChild? row27923Orientation.signs box27923_1_gram27_run0 0 0 3 7 (131622709821634) false = box27923_1_gram27_left := by decide +kernel

private def box27923_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram27_run0 0 0 3 7 (131622709821634) true).map Grid.toRows)
private def box27923_1_gram27_right : Option (Grid 12) := box27923_1_gram27_rightRows.map Grid.ofRows
private theorem box27923_1_gram27_right_eq : splitChild? row27923Orientation.signs box27923_1_gram27_run0 0 0 3 7 (131622709821634) true = box27923_1_gram27_right := by decide +kernel

private def box27923_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram27_left.bind (run row27923Orientation.signs 3 0x957397838273))).map Grid.toRows)
private def box27923_1_gram28_run0 : Option (Grid 12) := box27923_1_gram28_run0Rows.map Grid.ofRows
private theorem box27923_1_gram28_run0_eq : (box27923_1_gram27_left.bind (run row27923Orientation.signs 3 0x957397838273)) = box27923_1_gram28_run0 := by decide +kernel

private theorem box27923_1_gram28_run : box27923_1_gram27_left.bind (run row27923Orientation.signs 3 0x957397838273) = box27923_1_gram28_run0 :=
  box27923_1_gram28_run0_eq

private def box27923_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram28_run0 0 0 1 7 (-72688221154029) false).map Grid.toRows)
private def box27923_1_gram28_left : Option (Grid 12) := box27923_1_gram28_leftRows.map Grid.ofRows
private theorem box27923_1_gram28_left_eq : splitChild? row27923Orientation.signs box27923_1_gram28_run0 0 0 1 7 (-72688221154029) false = box27923_1_gram28_left := by decide +kernel

private def box27923_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram28_run0 0 0 1 7 (-72688221154029) true).map Grid.toRows)
private def box27923_1_gram28_right : Option (Grid 12) := box27923_1_gram28_rightRows.map Grid.ofRows
private theorem box27923_1_gram28_right_eq : splitChild? row27923Orientation.signs box27923_1_gram28_run0 0 0 1 7 (-72688221154029) true = box27923_1_gram28_right := by decide +kernel

private def box27923_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram28_left.bind (run row27923Orientation.signs 25 0x95729562965252b665b3b2536592635265329571527153212130632092839183827391736052813282715271327150717031))).map Grid.toRows)
private def box27923_1_gram29_run0 : Option (Grid 12) := box27923_1_gram29_run0Rows.map Grid.ofRows
private theorem box27923_1_gram29_run0_eq : (box27923_1_gram28_left.bind (run row27923Orientation.signs 25 0x95729562965252b665b3b2536592635265329571527153212130632092839183827391736052813282715271327150717031)) = box27923_1_gram29_run0 := by decide +kernel

private theorem box27923_1_gram29_run : box27923_1_gram28_left.bind (run row27923Orientation.signs 25 0x95729562965252b665b3b2536592635265329571527153212130632092839183827391736052813282715271327150717031) = box27923_1_gram29_run0 :=
  box27923_1_gram29_run0_eq

def box27923_1_gram29 : Tree 12 := .close 25 0x95729562965252b665b3b2536592635265329571527153212130632092839183827391736052813282715271327150717031
private theorem box27923_1_gram29_checked : box27923_1_gram29.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box27923_1_gram29_run (by decide +kernel)

private def box27923_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram28_right.bind (run row27923Orientation.signs 3 0x532154715271))).map Grid.toRows)
private def box27923_1_gram30_run0 : Option (Grid 12) := box27923_1_gram30_run0Rows.map Grid.ofRows
private theorem box27923_1_gram30_run0_eq : (box27923_1_gram28_right.bind (run row27923Orientation.signs 3 0x532154715271)) = box27923_1_gram30_run0 := by decide +kernel

private theorem box27923_1_gram30_run : box27923_1_gram28_right.bind (run row27923Orientation.signs 3 0x532154715271) = box27923_1_gram30_run0 :=
  box27923_1_gram30_run0_eq

private def box27923_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram30_run0 0 0 3 7 (121813936335925) false).map Grid.toRows)
private def box27923_1_gram30_left : Option (Grid 12) := box27923_1_gram30_leftRows.map Grid.ofRows
private theorem box27923_1_gram30_left_eq : splitChild? row27923Orientation.signs box27923_1_gram30_run0 0 0 3 7 (121813936335925) false = box27923_1_gram30_left := by decide +kernel

private def box27923_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram30_run0 0 0 3 7 (121813936335925) true).map Grid.toRows)
private def box27923_1_gram30_right : Option (Grid 12) := box27923_1_gram30_rightRows.map Grid.ofRows
private theorem box27923_1_gram30_right_eq : splitChild? row27923Orientation.signs box27923_1_gram30_run0 0 0 3 7 (121813936335925) true = box27923_1_gram30_right := by decide +kernel

private def box27923_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram30_left.bind (run row27923Orientation.signs 32 0xa742a732a791321042a9a2b6a395a29592a4a394a194a574a27495739273b253ba43a79194714371527142712180b475437581939783827391738073b75353717031))).map Grid.toRows)
private def box27923_1_gram31_run0 : Option (Grid 12) := box27923_1_gram31_run0Rows.map Grid.ofRows
private theorem box27923_1_gram31_run0_eq : (box27923_1_gram30_left.bind (run row27923Orientation.signs 32 0xa742a732a791321042a9a2b6a395a29592a4a394a194a574a27495739273b253ba43a79194714371527142712180b475437581939783827391738073b75353717031)) = box27923_1_gram31_run0 := by decide +kernel

private def box27923_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram31_run0.bind (run row27923Orientation.signs 1 0xa742))).map Grid.toRows)
private def box27923_1_gram31_run32 : Option (Grid 12) := box27923_1_gram31_run32Rows.map Grid.ofRows
private theorem box27923_1_gram31_run32_eq : (box27923_1_gram31_run0.bind (run row27923Orientation.signs 1 0xa742)) = box27923_1_gram31_run32 := by decide +kernel

private theorem box27923_1_gram31_run : box27923_1_gram30_left.bind (run row27923Orientation.signs 33 0xa742a732a791321042a9a2b6a395a29592a4a394a194a574a27495739273b253ba43a79194714371527142712180b475437581939783827391738073b75353717031) = box27923_1_gram31_run32 :=
  run_from_eq row27923Orientation.signs 32 1 0xa742a732a791321042a9a2b6a395a29592a4a394a194a574a27495739273b253ba43a79194714371527142712180b475437581939783827391738073b75353717031 box27923_1_gram31_run0_eq (box27923_1_gram31_run32_eq)

def box27923_1_gram31 : Tree 12 := .close 33 0xa742a732a791321042a9a2b6a395a29592a4a394a194a574a27495739273b253ba43a79194714371527142712180b475437581939783827391738073b75353717031
private theorem box27923_1_gram31_checked : box27923_1_gram31.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box27923_1_gram31_run (by decide +kernel)

private def box27923_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram30_right.bind (run row27923Orientation.signs 32 0x65b365939573956296526352527153212130321052b665b35273b253659265329571527153212130632097839283918395738273527391736352605281325371327150717031))).map Grid.toRows)
private def box27923_1_gram32_run0 : Option (Grid 12) := box27923_1_gram32_run0Rows.map Grid.ofRows
private theorem box27923_1_gram32_run0_eq : (box27923_1_gram30_right.bind (run row27923Orientation.signs 32 0x65b365939573956296526352527153212130321052b665b35273b253659265329571527153212130632097839283918395738273527391736352605281325371327150717031)) = box27923_1_gram32_run0 := by decide +kernel

private def box27923_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram32_run0.bind (run row27923Orientation.signs 3 0x65b365939573))).map Grid.toRows)
private def box27923_1_gram32_run32 : Option (Grid 12) := box27923_1_gram32_run32Rows.map Grid.ofRows
private theorem box27923_1_gram32_run32_eq : (box27923_1_gram32_run0.bind (run row27923Orientation.signs 3 0x65b365939573)) = box27923_1_gram32_run32 := by decide +kernel

private theorem box27923_1_gram32_run : box27923_1_gram30_right.bind (run row27923Orientation.signs 35 0x65b365939573956296526352527153212130321052b665b35273b253659265329571527153212130632097839283918395738273527391736352605281325371327150717031) = box27923_1_gram32_run32 :=
  run_from_eq row27923Orientation.signs 32 3 0x65b365939573956296526352527153212130321052b665b35273b253659265329571527153212130632097839283918395738273527391736352605281325371327150717031 box27923_1_gram32_run0_eq (box27923_1_gram32_run32_eq)

def box27923_1_gram32 : Tree 12 := .close 35 0x65b365939573956296526352527153212130321052b665b35273b253659265329571527153212130632097839283918395738273527391736352605281325371327150717031
private theorem box27923_1_gram32_checked : box27923_1_gram32.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box27923_1_gram32_run (by decide +kernel)

def box27923_1_gram30 : Tree 12 := .split 3 0x532154715271 3 7 (121813936335925) box27923_1_gram31 box27923_1_gram32
private theorem box27923_1_gram30_checked : box27923_1_gram30.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box27923_1_gram30_run box27923_1_gram30_left_eq box27923_1_gram30_right_eq box27923_1_gram31_checked box27923_1_gram32_checked

def box27923_1_gram28 : Tree 12 := .split 3 0x957397838273 1 7 (-72688221154029) box27923_1_gram29 box27923_1_gram30
private theorem box27923_1_gram28_checked : box27923_1_gram28.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box27923_1_gram28_run box27923_1_gram28_left_eq box27923_1_gram28_right_eq box27923_1_gram29_checked box27923_1_gram30_checked

private def box27923_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram27_right.bind (run row27923Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27923_1_gram33_run0 : Option (Grid 12) := box27923_1_gram33_run0Rows.map Grid.ofRows
private theorem box27923_1_gram33_run0_eq : (box27923_1_gram27_right.bind (run row27923Orientation.signs 3 0x321021733271)) = box27923_1_gram33_run0 := by decide +kernel

private theorem box27923_1_gram33_run : box27923_1_gram27_right.bind (run row27923Orientation.signs 3 0x321021733271) = box27923_1_gram33_run0 :=
  box27923_1_gram33_run0_eq

def box27923_1_gram33 : Tree 12 := .close 3 0x321021733271
private theorem box27923_1_gram33_checked : box27923_1_gram33.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box27923_1_gram33_run (by decide +kernel)

def box27923_1_gram27 : Tree 12 := .split 7 0x9540948080735043547143717031 3 7 (131622709821634) box27923_1_gram28 box27923_1_gram33
private theorem box27923_1_gram27_checked : box27923_1_gram27.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram25_right = true :=
  Tree.checkToFrom_split_eq box27923_1_gram27_run box27923_1_gram27_left_eq box27923_1_gram27_right_eq box27923_1_gram28_checked box27923_1_gram33_checked

def box27923_1_gram25 : Tree 12 := .split 14 0x42819572703232109283827373212130321021303210213082713271 1 7 (-83234202897733) box27923_1_gram26 box27923_1_gram27
private theorem box27923_1_gram25_checked : box27923_1_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27923_1_gram25_run box27923_1_gram25_left_eq box27923_1_gram25_right_eq box27923_1_gram26_checked box27923_1_gram27_checked

private def box27923_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram24_right.bind (run row27923Orientation.signs 14 0x21303210715454713271213071545471715454713271854171545471))).map Grid.toRows)
private def box27923_1_gram34_run0 : Option (Grid 12) := box27923_1_gram34_run0Rows.map Grid.ofRows
private theorem box27923_1_gram34_run0_eq : (box27923_1_gram24_right.bind (run row27923Orientation.signs 14 0x21303210715454713271213071545471715454713271854171545471)) = box27923_1_gram34_run0 := by decide +kernel

private theorem box27923_1_gram34_run : box27923_1_gram24_right.bind (run row27923Orientation.signs 14 0x21303210715454713271213071545471715454713271854171545471) = box27923_1_gram34_run0 :=
  box27923_1_gram34_run0_eq

private def box27923_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram34_run0 0 0 3 7 (136243925073713) false).map Grid.toRows)
private def box27923_1_gram34_left : Option (Grid 12) := box27923_1_gram34_leftRows.map Grid.ofRows
private theorem box27923_1_gram34_left_eq : splitChild? row27923Orientation.signs box27923_1_gram34_run0 0 0 3 7 (136243925073713) false = box27923_1_gram34_left := by decide +kernel

private def box27923_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram34_run0 0 0 3 7 (136243925073713) true).map Grid.toRows)
private def box27923_1_gram34_right : Option (Grid 12) := box27923_1_gram34_rightRows.map Grid.ofRows
private theorem box27923_1_gram34_right_eq : splitChild? row27923Orientation.signs box27923_1_gram34_run0 0 0 3 7 (136243925073713) true = box27923_1_gram34_right := by decide +kernel

private def box27923_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram34_left.bind (run row27923Orientation.signs 32 0xb4535471537143718271527140515021435021303210a5747154819391735043547143713271502143502130321095b871549783b973b7535471537152715321502121303210))).map Grid.toRows)
private def box27923_1_gram35_run0 : Option (Grid 12) := box27923_1_gram35_run0Rows.map Grid.ofRows
private theorem box27923_1_gram35_run0_eq : (box27923_1_gram34_left.bind (run row27923Orientation.signs 32 0xb4535471537143718271527140515021435021303210a5747154819391735043547143713271502143502130321095b871549783b973b7535471537152715321502121303210)) = box27923_1_gram35_run0 := by decide +kernel

private def box27923_1_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram35_run0.bind (run row27923Orientation.signs 3 0xb45354715371))).map Grid.toRows)
private def box27923_1_gram35_run32 : Option (Grid 12) := box27923_1_gram35_run32Rows.map Grid.ofRows
private theorem box27923_1_gram35_run32_eq : (box27923_1_gram35_run0.bind (run row27923Orientation.signs 3 0xb45354715371)) = box27923_1_gram35_run32 := by decide +kernel

private theorem box27923_1_gram35_run : box27923_1_gram34_left.bind (run row27923Orientation.signs 35 0xb4535471537143718271527140515021435021303210a5747154819391735043547143713271502143502130321095b871549783b973b7535471537152715321502121303210) = box27923_1_gram35_run32 :=
  run_from_eq row27923Orientation.signs 32 3 0xb4535471537143718271527140515021435021303210a5747154819391735043547143713271502143502130321095b871549783b973b7535471537152715321502121303210 box27923_1_gram35_run0_eq (box27923_1_gram35_run32_eq)

private def box27923_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram35_run32 0 0 3 7 (124124543961965) false).map Grid.toRows)
private def box27923_1_gram35_left : Option (Grid 12) := box27923_1_gram35_leftRows.map Grid.ofRows
private theorem box27923_1_gram35_left_eq : splitChild? row27923Orientation.signs box27923_1_gram35_run32 0 0 3 7 (124124543961965) false = box27923_1_gram35_left := by decide +kernel

private def box27923_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram35_run32 0 0 3 7 (124124543961965) true).map Grid.toRows)
private def box27923_1_gram35_right : Option (Grid 12) := box27923_1_gram35_rightRows.map Grid.ofRows
private theorem box27923_1_gram35_right_eq : splitChild? row27923Orientation.signs box27923_1_gram35_run32 0 0 3 7 (124124543961965) true = box27923_1_gram35_right := by decide +kernel

private def box27923_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram35_left.bind (run row27923Orientation.signs 24 0xa154a5939573a172a352a791a781a2818271a8212180a897a2b6a19481939783948391738073b253ba43537143717031))).map Grid.toRows)
private def box27923_1_gram36_run0 : Option (Grid 12) := box27923_1_gram36_run0Rows.map Grid.ofRows
private theorem box27923_1_gram36_run0_eq : (box27923_1_gram35_left.bind (run row27923Orientation.signs 24 0xa154a5939573a172a352a791a781a2818271a8212180a897a2b6a19481939783948391738073b253ba43537143717031)) = box27923_1_gram36_run0 := by decide +kernel

private theorem box27923_1_gram36_run : box27923_1_gram35_left.bind (run row27923Orientation.signs 24 0xa154a5939573a172a352a791a781a2818271a8212180a897a2b6a19481939783948391738073b253ba43537143717031) = box27923_1_gram36_run0 :=
  box27923_1_gram36_run0_eq

def box27923_1_gram36 : Tree 12 := .close 24 0xa154a5939573a172a352a791a781a2818271a8212180a897a2b6a19481939783948391738073b253ba43537143717031
private theorem box27923_1_gram36_checked : box27923_1_gram36.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box27923_1_gram36_run (by decide +kernel)

private def box27923_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram35_right.bind (run row27923Orientation.signs 27 0x51a4a194a174a7549483a592a742847152714271425194802130a2b68193928395738273917390738073b253ba435371437132717031))).map Grid.toRows)
private def box27923_1_gram37_run0 : Option (Grid 12) := box27923_1_gram37_run0Rows.map Grid.ofRows
private theorem box27923_1_gram37_run0_eq : (box27923_1_gram35_right.bind (run row27923Orientation.signs 27 0x51a4a194a174a7549483a592a742847152714271425194802130a2b68193928395738273917390738073b253ba435371437132717031)) = box27923_1_gram37_run0 := by decide +kernel

private theorem box27923_1_gram37_run : box27923_1_gram35_right.bind (run row27923Orientation.signs 27 0x51a4a194a174a7549483a592a742847152714271425194802130a2b68193928395738273917390738073b253ba435371437132717031) = box27923_1_gram37_run0 :=
  box27923_1_gram37_run0_eq

def box27923_1_gram37 : Tree 12 := .close 27 0x51a4a194a174a7549483a592a742847152714271425194802130a2b68193928395738273917390738073b253ba435371437132717031
private theorem box27923_1_gram37_checked : box27923_1_gram37.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box27923_1_gram37_run (by decide +kernel)

def box27923_1_gram35 : Tree 12 := .split 35 0xb4535471537143718271527140515021435021303210a5747154819391735043547143713271502143502130321095b871549783b973b7535471537152715321502121303210 3 7 (124124543961965) box27923_1_gram36 box27923_1_gram37
private theorem box27923_1_gram35_checked : box27923_1_gram35.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box27923_1_gram35_run box27923_1_gram35_left_eq box27923_1_gram35_right_eq box27923_1_gram36_checked box27923_1_gram37_checked

private def box27923_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram34_right.bind (run row27923Orientation.signs 5 0x32102173327173213210))).map Grid.toRows)
private def box27923_1_gram38_run0 : Option (Grid 12) := box27923_1_gram38_run0Rows.map Grid.ofRows
private theorem box27923_1_gram38_run0_eq : (box27923_1_gram34_right.bind (run row27923Orientation.signs 5 0x32102173327173213210)) = box27923_1_gram38_run0 := by decide +kernel

private theorem box27923_1_gram38_run : box27923_1_gram34_right.bind (run row27923Orientation.signs 5 0x32102173327173213210) = box27923_1_gram38_run0 :=
  box27923_1_gram38_run0_eq

def box27923_1_gram38 : Tree 12 := .close 5 0x32102173327173213210
private theorem box27923_1_gram38_checked : box27923_1_gram38.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box27923_1_gram38_run (by decide +kernel)

def box27923_1_gram34 : Tree 12 := .split 14 0x21303210715454713271213071545471715454713271854171545471 3 7 (136243925073713) box27923_1_gram35 box27923_1_gram38
private theorem box27923_1_gram34_checked : box27923_1_gram34.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box27923_1_gram34_run box27923_1_gram34_left_eq box27923_1_gram34_right_eq box27923_1_gram35_checked box27923_1_gram38_checked

def box27923_1_gram24 : Tree 12 := .split 0 0x0 1 7 (-62142239410325) box27923_1_gram25 box27923_1_gram34
theorem box27923_1_gram24_checked : box27923_1_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27923_1_gram24_run box27923_1_gram24_left_eq box27923_1_gram24_right_eq box27923_1_gram25_checked box27923_1_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
