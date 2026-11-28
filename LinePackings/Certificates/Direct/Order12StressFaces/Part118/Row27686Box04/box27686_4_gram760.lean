module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram716_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_4_gram760_run0 : Option (Grid 12) := box27686_4_gram760_run0Rows.map Grid.ofRows
private theorem box27686_4_gram760_run0_eq : (box27686_4_gram716_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_4_gram760_run0 := by decide +kernel

private theorem box27686_4_gram760_run : box27686_4_gram716_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_4_gram760_run0 :=
  box27686_4_gram760_run0_eq

private def box27686_4_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram760_run0 0 0 3 7 (83676461988377) false).map Grid.toRows)
private def box27686_4_gram760_left : Option (Grid 12) := box27686_4_gram760_leftRows.map Grid.ofRows
private theorem box27686_4_gram760_left_eq : splitChild? row27686Orientation.signs box27686_4_gram760_run0 0 0 3 7 (83676461988377) false = box27686_4_gram760_left := by decide +kernel

private def box27686_4_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram760_run0 0 0 3 7 (83676461988377) true).map Grid.toRows)
private def box27686_4_gram760_right : Option (Grid 12) := box27686_4_gram760_rightRows.map Grid.ofRows
private theorem box27686_4_gram760_right_eq : splitChild? row27686Orientation.signs box27686_4_gram760_run0 0 0 3 7 (83676461988377) true = box27686_4_gram760_right := by decide +kernel

private def box27686_4_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram760_left.bind (run row27686Orientation.signs 3 0x9541547175a3))).map Grid.toRows)
private def box27686_4_gram761_run0 : Option (Grid 12) := box27686_4_gram761_run0Rows.map Grid.ofRows
private theorem box27686_4_gram761_run0_eq : (box27686_4_gram760_left.bind (run row27686Orientation.signs 3 0x9541547175a3)) = box27686_4_gram761_run0 := by decide +kernel

private theorem box27686_4_gram761_run : box27686_4_gram760_left.bind (run row27686Orientation.signs 3 0x9541547175a3) = box27686_4_gram761_run0 :=
  box27686_4_gram761_run0_eq

private def box27686_4_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram761_run0 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram761_left : Option (Grid 12) := box27686_4_gram761_leftRows.map Grid.ofRows
private theorem box27686_4_gram761_left_eq : splitChild? row27686Orientation.signs box27686_4_gram761_run0 0 0 1 7 (-86612758542121) false = box27686_4_gram761_left := by decide +kernel

private def box27686_4_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram761_run0 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram761_right : Option (Grid 12) := box27686_4_gram761_rightRows.map Grid.ofRows
private theorem box27686_4_gram761_right_eq : splitChild? row27686Orientation.signs box27686_4_gram761_run0 0 0 1 7 (-86612758542121) true = box27686_4_gram761_right := by decide +kernel

private def box27686_4_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram761_left.bind (run row27686Orientation.signs 6 0x753171a5a17575a353717531))).map Grid.toRows)
private def box27686_4_gram762_run0 : Option (Grid 12) := box27686_4_gram762_run0Rows.map Grid.ofRows
private theorem box27686_4_gram762_run0_eq : (box27686_4_gram761_left.bind (run row27686Orientation.signs 6 0x753171a5a17575a353717531)) = box27686_4_gram762_run0 := by decide +kernel

private theorem box27686_4_gram762_run : box27686_4_gram761_left.bind (run row27686Orientation.signs 6 0x753171a5a17575a353717531) = box27686_4_gram762_run0 :=
  box27686_4_gram762_run0_eq

def box27686_4_gram762 : Tree 12 := .close 6 0x753171a5a17575a353717531
private theorem box27686_4_gram762_checked : box27686_4_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram761_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram762_run (by decide +kernel)

private theorem box27686_4_gram763_run : box27686_4_gram761_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram761_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram761_right

private def box27686_4_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram761_right 0 0 1 10 (181001405833038) false).map Grid.toRows)
private def box27686_4_gram763_left : Option (Grid 12) := box27686_4_gram763_leftRows.map Grid.ofRows
private theorem box27686_4_gram763_left_eq : splitChild? row27686Orientation.signs box27686_4_gram761_right 0 0 1 10 (181001405833038) false = box27686_4_gram763_left := by decide +kernel

private def box27686_4_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram761_right 0 0 1 10 (181001405833038) true).map Grid.toRows)
private def box27686_4_gram763_right : Option (Grid 12) := box27686_4_gram763_rightRows.map Grid.ofRows
private theorem box27686_4_gram763_right_eq : splitChild? row27686Orientation.signs box27686_4_gram761_right 0 0 1 10 (181001405833038) true = box27686_4_gram763_right := by decide +kernel

private def box27686_4_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram763_left.bind (run row27686Orientation.signs 9 0x95405073547170515431403143a775a1a471))).map Grid.toRows)
private def box27686_4_gram764_run0 : Option (Grid 12) := box27686_4_gram764_run0Rows.map Grid.ofRows
private theorem box27686_4_gram764_run0_eq : (box27686_4_gram763_left.bind (run row27686Orientation.signs 9 0x95405073547170515431403143a775a1a471)) = box27686_4_gram764_run0 := by decide +kernel

private theorem box27686_4_gram764_run : box27686_4_gram763_left.bind (run row27686Orientation.signs 9 0x95405073547170515431403143a775a1a471) = box27686_4_gram764_run0 :=
  box27686_4_gram764_run0_eq

private def box27686_4_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram764_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram764_left : Option (Grid 12) := box27686_4_gram764_leftRows.map Grid.ofRows
private theorem box27686_4_gram764_left_eq : splitChild? row27686Orientation.signs box27686_4_gram764_run0 0 0 3 7 (71572960896630) false = box27686_4_gram764_left := by decide +kernel

private def box27686_4_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram764_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram764_right : Option (Grid 12) := box27686_4_gram764_rightRows.map Grid.ofRows
private theorem box27686_4_gram764_right_eq : splitChild? row27686Orientation.signs box27686_4_gram764_run0 0 0 3 7 (71572960896630) true = box27686_4_gram764_right := by decide +kernel

private def box27686_4_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram764_left.bind (run row27686Orientation.signs 12 0x32a7a273a34132a043a7a273a051a3413270975343717031))).map Grid.toRows)
private def box27686_4_gram765_run0 : Option (Grid 12) := box27686_4_gram765_run0Rows.map Grid.ofRows
private theorem box27686_4_gram765_run0_eq : (box27686_4_gram764_left.bind (run row27686Orientation.signs 12 0x32a7a273a34132a043a7a273a051a3413270975343717031)) = box27686_4_gram765_run0 := by decide +kernel

private theorem box27686_4_gram765_run : box27686_4_gram764_left.bind (run row27686Orientation.signs 12 0x32a7a273a34132a043a7a273a051a3413270975343717031) = box27686_4_gram765_run0 :=
  box27686_4_gram765_run0_eq

private def box27686_4_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram765_run0 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram765_left : Option (Grid 12) := box27686_4_gram765_leftRows.map Grid.ofRows
private theorem box27686_4_gram765_left_eq : splitChild? row27686Orientation.signs box27686_4_gram765_run0 0 0 1 7 (-74802887105749) false = box27686_4_gram765_left := by decide +kernel

private def box27686_4_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram765_run0 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram765_right : Option (Grid 12) := box27686_4_gram765_rightRows.map Grid.ofRows
private theorem box27686_4_gram765_right_eq : splitChild? row27686Orientation.signs box27686_4_gram765_run0 0 0 1 7 (-74802887105749) true = box27686_4_gram765_right := by decide +kernel

private def box27686_4_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram765_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637575a3957396715371862176219540213061a5a67575a38193987382735031a62132a0213061a58793a27376a263725371a62132a0984097409140213084a732a761a5a67587a375a3a27380739143a34154314031327043a732a787a3a471a371537143717031))).map Grid.toRows)
private def box27686_4_gram766_run0 : Option (Grid 12) := box27686_4_gram766_run0Rows.map Grid.ofRows
private theorem box27686_4_gram766_run0_eq : (box27686_4_gram765_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637575a3957396715371862176219540213061a5a67575a38193987382735031a62132a0213061a58793a27376a263725371a62132a0984097409140213084a732a761a5a67587a375a3a27380739143a34154314031327043a732a787a3a471a371537143717031)) = box27686_4_gram766_run0 := by decide +kernel

private def box27686_4_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram766_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69675637575a3957396715371862176219540213061a5a67575a38193987382735031a62132a0213061a5))).map Grid.toRows)
private def box27686_4_gram766_run32 : Option (Grid 12) := box27686_4_gram766_run32Rows.map Grid.ofRows
private theorem box27686_4_gram766_run32_eq : (box27686_4_gram766_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69675637575a3957396715371862176219540213061a5a67575a38193987382735031a62132a0213061a5)) = box27686_4_gram766_run32 := by decide +kernel

private theorem box27686_4_gram766_run : box27686_4_gram765_left.bind (run row27686Orientation.signs 57 0x63b996b8b39898b69675637575a3957396715371862176219540213061a5a67575a38193987382735031a62132a0213061a58793a27376a263725371a62132a0984097409140213084a732a761a5a67587a375a3a27380739143a34154314031327043a732a787a3a471a371537143717031) = box27686_4_gram766_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63b996b8b39898b69675637575a3957396715371862176219540213061a5a67575a38193987382735031a62132a0213061a58793a27376a263725371a62132a0984097409140213084a732a761a5a67587a375a3a27380739143a34154314031327043a732a787a3a471a371537143717031 box27686_4_gram766_run0_eq (box27686_4_gram766_run32_eq)

def box27686_4_gram766 : Tree 12 := .close 57 0x63b996b8b39898b69675637575a3957396715371862176219540213061a5a67575a38193987382735031a62132a0213061a58793a27376a263725371a62132a0984097409140213084a732a761a5a67587a375a3a27380739143a34154314031327043a732a787a3a471a371537143717031
private theorem box27686_4_gram766_checked : box27686_4_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram765_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram766_run (by decide +kernel)

private def box27686_4_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram765_right.bind (run row27686Orientation.signs 32 0x8073738270828072827182612130321086b921a798b69675617597a387a375a380a3a983a273a372967195715371a0515031862176219840974091402130321084a721a761a5a67587a375a390a380a3a2738273807376a2a37282a15371a0515031a62132a0a9402130321032a721a761a5a67587a375a390a3a2735371a341403132a0a9402130321032a721a7a273a0739143a07287a175a1a471a3714371703132a02130))).map Grid.toRows)
private def box27686_4_gram767_run0 : Option (Grid 12) := box27686_4_gram767_run0Rows.map Grid.ofRows
private theorem box27686_4_gram767_run0_eq : (box27686_4_gram765_right.bind (run row27686Orientation.signs 32 0x8073738270828072827182612130321086b921a798b69675617597a387a375a380a3a983a273a372967195715371a0515031862176219840974091402130321084a721a761a5a67587a375a390a380a3a2738273807376a2a37282a15371a0515031a62132a0a9402130321032a721a761a5a67587a375a390a3a2735371a341403132a0a9402130321032a721a7a273a0739143a07287a175a1a471a3714371703132a02130)) = box27686_4_gram767_run0 := by decide +kernel

private def box27686_4_gram767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram767_run0.bind (run row27686Orientation.signs 32 0x8073738270828072827182612130321086b921a798b69675617597a387a375a380a3a983a273a372967195715371a0515031862176219840974091402130321084a721a761a5a67587a375a390a380a3a2738273807376a2a37282a15371a0515031a62132a0))).map Grid.toRows)
private def box27686_4_gram767_run32 : Option (Grid 12) := box27686_4_gram767_run32Rows.map Grid.ofRows
private theorem box27686_4_gram767_run32_eq : (box27686_4_gram767_run0.bind (run row27686Orientation.signs 32 0x8073738270828072827182612130321086b921a798b69675617597a387a375a380a3a983a273a372967195715371a0515031862176219840974091402130321084a721a761a5a67587a375a390a380a3a2738273807376a2a37282a15371a0515031a62132a0)) = box27686_4_gram767_run32 := by decide +kernel

private def box27686_4_gram767_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram767_run32.bind (run row27686Orientation.signs 19 0x8073738270828072827182612130321086b921a798b69675617597a387a375a380a3a983a273))).map Grid.toRows)
private def box27686_4_gram767_run64 : Option (Grid 12) := box27686_4_gram767_run64Rows.map Grid.ofRows
private theorem box27686_4_gram767_run64_eq : (box27686_4_gram767_run32.bind (run row27686Orientation.signs 19 0x8073738270828072827182612130321086b921a798b69675617597a387a375a380a3a983a273)) = box27686_4_gram767_run64 := by decide +kernel

private theorem box27686_4_gram767_run : box27686_4_gram765_right.bind (run row27686Orientation.signs 83 0x8073738270828072827182612130321086b921a798b69675617597a387a375a380a3a983a273a372967195715371a0515031862176219840974091402130321084a721a761a5a67587a375a390a380a3a2738273807376a2a37282a15371a0515031a62132a0a9402130321032a721a761a5a67587a375a390a3a2735371a341403132a0a9402130321032a721a7a273a0739143a07287a175a1a471a3714371703132a02130) = box27686_4_gram767_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x8073738270828072827182612130321086b921a798b69675617597a387a375a380a3a983a273a372967195715371a0515031862176219840974091402130321084a721a761a5a67587a375a390a380a3a2738273807376a2a37282a15371a0515031a62132a0a9402130321032a721a761a5a67587a375a390a3a2735371a341403132a0a9402130321032a721a7a273a0739143a07287a175a1a471a3714371703132a02130 box27686_4_gram767_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x8073738270828072827182612130321086b921a798b69675617597a387a375a380a3a983a273a372967195715371a0515031862176219840974091402130321084a721a761a5a67587a375a390a380a3a2738273807376a2a37282a15371a0515031a62132a0 box27686_4_gram767_run32_eq (box27686_4_gram767_run64_eq))

def box27686_4_gram767 : Tree 12 := .close 83 0x8073738270828072827182612130321086b921a798b69675617597a387a375a380a3a983a273a372967195715371a0515031862176219840974091402130321084a721a761a5a67587a375a390a380a3a2738273807376a2a37282a15371a0515031a62132a0a9402130321032a721a761a5a67587a375a390a3a2735371a341403132a0a9402130321032a721a7a273a0739143a07287a175a1a471a3714371703132a02130
private theorem box27686_4_gram767_checked : box27686_4_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram765_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram767_run (by decide +kernel)

def box27686_4_gram765 : Tree 12 := .split 12 0x32a7a273a34132a043a7a273a051a3413270975343717031 1 7 (-74802887105749) box27686_4_gram766 box27686_4_gram767
private theorem box27686_4_gram765_checked : box27686_4_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram764_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram765_run box27686_4_gram765_left_eq box27686_4_gram765_right_eq box27686_4_gram766_checked box27686_4_gram767_checked

private def box27686_4_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram764_right.bind (run row27686Orientation.signs 32 0x84a732a7917661a587a3a2738273914396718261a651a3514031a6218621762132a09740213043a732a761a5a273827391435371a651a451a3517051543150314031a62132a043a732a761a587a375a3a273a62132a061a5a2735371a351a621213032a761a575a332a0a273647263725371a351423132a0213075a3a273537132a032a775a3a273a351a0518073975353717031))).map Grid.toRows)
private def box27686_4_gram768_run0 : Option (Grid 12) := box27686_4_gram768_run0Rows.map Grid.ofRows
private theorem box27686_4_gram768_run0_eq : (box27686_4_gram764_right.bind (run row27686Orientation.signs 32 0x84a732a7917661a587a3a2738273914396718261a651a3514031a6218621762132a09740213043a732a761a5a273827391435371a651a451a3517051543150314031a62132a043a732a761a587a375a3a273a62132a061a5a2735371a351a621213032a761a575a332a0a273647263725371a351423132a0213075a3a273537132a032a775a3a273a351a0518073975353717031)) = box27686_4_gram768_run0 := by decide +kernel

private def box27686_4_gram768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram768_run0.bind (run row27686Orientation.signs 32 0x84a732a7917661a587a3a2738273914396718261a651a3514031a6218621762132a09740213043a732a761a5a273827391435371a651a451a3517051543150314031a62132a043a732a761a587a375a3a273a621))).map Grid.toRows)
private def box27686_4_gram768_run32 : Option (Grid 12) := box27686_4_gram768_run32Rows.map Grid.ofRows
private theorem box27686_4_gram768_run32_eq : (box27686_4_gram768_run0.bind (run row27686Orientation.signs 32 0x84a732a7917661a587a3a2738273914396718261a651a3514031a6218621762132a09740213043a732a761a5a273827391435371a651a451a3517051543150314031a62132a043a732a761a587a375a3a273a621)) = box27686_4_gram768_run32 := by decide +kernel

private def box27686_4_gram768_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram768_run32.bind (run row27686Orientation.signs 10 0x84a732a7917661a587a3a2738273914396718261))).map Grid.toRows)
private def box27686_4_gram768_run64 : Option (Grid 12) := box27686_4_gram768_run64Rows.map Grid.ofRows
private theorem box27686_4_gram768_run64_eq : (box27686_4_gram768_run32.bind (run row27686Orientation.signs 10 0x84a732a7917661a587a3a2738273914396718261)) = box27686_4_gram768_run64 := by decide +kernel

private theorem box27686_4_gram768_run : box27686_4_gram764_right.bind (run row27686Orientation.signs 74 0x84a732a7917661a587a3a2738273914396718261a651a3514031a6218621762132a09740213043a732a761a5a273827391435371a651a451a3517051543150314031a62132a043a732a761a587a375a3a273a62132a061a5a2735371a351a621213032a761a575a332a0a273647263725371a351423132a0213075a3a273537132a032a775a3a273a351a0518073975353717031) = box27686_4_gram768_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x84a732a7917661a587a3a2738273914396718261a651a3514031a6218621762132a09740213043a732a761a5a273827391435371a651a451a3517051543150314031a62132a043a732a761a587a375a3a273a62132a061a5a2735371a351a621213032a761a575a332a0a273647263725371a351423132a0213075a3a273537132a032a775a3a273a351a0518073975353717031 box27686_4_gram768_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x84a732a7917661a587a3a2738273914396718261a651a3514031a6218621762132a09740213043a732a761a5a273827391435371a651a451a3517051543150314031a62132a043a732a761a587a375a3a273a621 box27686_4_gram768_run32_eq (box27686_4_gram768_run64_eq))

private def box27686_4_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram768_run64 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram768_left : Option (Grid 12) := box27686_4_gram768_leftRows.map Grid.ofRows
private theorem box27686_4_gram768_left_eq : splitChild? row27686Orientation.signs box27686_4_gram768_run64 0 0 1 7 (-74802887105749) false = box27686_4_gram768_left := by decide +kernel

private def box27686_4_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram768_run64 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram768_right : Option (Grid 12) := box27686_4_gram768_rightRows.map Grid.ofRows
private theorem box27686_4_gram768_right_eq : splitChild? row27686Orientation.signs box27686_4_gram768_run64 0 0 1 7 (-74802887105749) true = box27686_4_gram768_right := by decide +kernel

private def box27686_4_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram768_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_4_gram769_run0 : Option (Grid 12) := box27686_4_gram769_run0Rows.map Grid.ofRows
private theorem box27686_4_gram769_run0_eq : (box27686_4_gram768_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_4_gram769_run0 := by decide +kernel

private theorem box27686_4_gram769_run : box27686_4_gram768_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_4_gram769_run0 :=
  box27686_4_gram769_run0_eq

def box27686_4_gram769 : Tree 12 := .close 2 0x71a57531
private theorem box27686_4_gram769_checked : box27686_4_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram768_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram769_run (by decide +kernel)

private def box27686_4_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram768_right.bind (run row27686Orientation.signs 32 0x819798b6917661a5976497a387a36493a983a6738673a37281329671647187618261a65197417621a3216321a94098402130321086b984a732a721a798b6917661a56375a273a07380739143a07275a1a6719671a471a3714371a65170318621762132a0984097402130))).map Grid.toRows)
private def box27686_4_gram770_run0 : Option (Grid 12) := box27686_4_gram770_run0Rows.map Grid.ofRows
private theorem box27686_4_gram770_run0_eq : (box27686_4_gram768_right.bind (run row27686Orientation.signs 32 0x819798b6917661a5976497a387a36493a983a6738673a37281329671647187618261a65197417621a3216321a94098402130321086b984a732a721a798b6917661a56375a273a07380739143a07275a1a6719671a471a3714371a65170318621762132a0984097402130)) = box27686_4_gram770_run0 := by decide +kernel

private def box27686_4_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram770_run0.bind (run row27686Orientation.signs 21 0x819798b6917661a5976497a387a36493a983a6738673a37281329671647187618261a65197417621a321))).map Grid.toRows)
private def box27686_4_gram770_run32 : Option (Grid 12) := box27686_4_gram770_run32Rows.map Grid.ofRows
private theorem box27686_4_gram770_run32_eq : (box27686_4_gram770_run0.bind (run row27686Orientation.signs 21 0x819798b6917661a5976497a387a36493a983a6738673a37281329671647187618261a65197417621a321)) = box27686_4_gram770_run32 := by decide +kernel

private theorem box27686_4_gram770_run : box27686_4_gram768_right.bind (run row27686Orientation.signs 53 0x819798b6917661a5976497a387a36493a983a6738673a37281329671647187618261a65197417621a3216321a94098402130321086b984a732a721a798b6917661a56375a273a07380739143a07275a1a6719671a471a3714371a65170318621762132a0984097402130) = box27686_4_gram770_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x819798b6917661a5976497a387a36493a983a6738673a37281329671647187618261a65197417621a3216321a94098402130321086b984a732a721a798b6917661a56375a273a07380739143a07275a1a6719671a471a3714371a65170318621762132a0984097402130 box27686_4_gram770_run0_eq (box27686_4_gram770_run32_eq)

def box27686_4_gram770 : Tree 12 := .close 53 0x819798b6917661a5976497a387a36493a983a6738673a37281329671647187618261a65197417621a3216321a94098402130321086b984a732a721a798b6917661a56375a273a07380739143a07275a1a6719671a471a3714371a65170318621762132a0984097402130
private theorem box27686_4_gram770_checked : box27686_4_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram768_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram770_run (by decide +kernel)

def box27686_4_gram768 : Tree 12 := .split 74 0x84a732a7917661a587a3a2738273914396718261a651a3514031a6218621762132a09740213043a732a761a5a273827391435371a651a451a3517051543150314031a62132a043a732a761a587a375a3a273a62132a061a5a2735371a351a621213032a761a575a332a0a273647263725371a351423132a0213075a3a273537132a032a775a3a273a351a0518073975353717031 1 7 (-74802887105749) box27686_4_gram769 box27686_4_gram770
private theorem box27686_4_gram768_checked : box27686_4_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram764_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram768_run box27686_4_gram768_left_eq box27686_4_gram768_right_eq box27686_4_gram769_checked box27686_4_gram770_checked

def box27686_4_gram764 : Tree 12 := .split 9 0x95405073547170515431403143a775a1a471 3 7 (71572960896630) box27686_4_gram765 box27686_4_gram768
private theorem box27686_4_gram764_checked : box27686_4_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram763_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram764_run box27686_4_gram764_left_eq box27686_4_gram764_right_eq box27686_4_gram765_checked box27686_4_gram768_checked

private def box27686_4_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram763_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_4_gram771_run0 : Option (Grid 12) := box27686_4_gram771_run0Rows.map Grid.ofRows
private theorem box27686_4_gram771_run0_eq : (box27686_4_gram763_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_4_gram771_run0 := by decide +kernel

private theorem box27686_4_gram771_run : box27686_4_gram763_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_4_gram771_run0 :=
  box27686_4_gram771_run0_eq

def box27686_4_gram771 : Tree 12 := .close 1 0xa531
private theorem box27686_4_gram771_checked : box27686_4_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram763_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram771_run (by decide +kernel)

def box27686_4_gram763 : Tree 12 := .split 0 0x0 1 10 (181001405833038) box27686_4_gram764 box27686_4_gram771
private theorem box27686_4_gram763_checked : box27686_4_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram761_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram763_run box27686_4_gram763_left_eq box27686_4_gram763_right_eq box27686_4_gram764_checked box27686_4_gram771_checked

def box27686_4_gram761 : Tree 12 := .split 3 0x9541547175a3 1 7 (-86612758542121) box27686_4_gram762 box27686_4_gram763
private theorem box27686_4_gram761_checked : box27686_4_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram760_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram761_run box27686_4_gram761_left_eq box27686_4_gram761_right_eq box27686_4_gram762_checked box27686_4_gram763_checked

private def box27686_4_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram760_right.bind (run row27686Orientation.signs 8 0xa751753171a5a175753171a575a37531))).map Grid.toRows)
private def box27686_4_gram772_run0 : Option (Grid 12) := box27686_4_gram772_run0Rows.map Grid.ofRows
private theorem box27686_4_gram772_run0_eq : (box27686_4_gram760_right.bind (run row27686Orientation.signs 8 0xa751753171a5a175753171a575a37531)) = box27686_4_gram772_run0 := by decide +kernel

private theorem box27686_4_gram772_run : box27686_4_gram760_right.bind (run row27686Orientation.signs 8 0xa751753171a5a175753171a575a37531) = box27686_4_gram772_run0 :=
  box27686_4_gram772_run0_eq

def box27686_4_gram772 : Tree 12 := .close 8 0xa751753171a5a175753171a575a37531
private theorem box27686_4_gram772_checked : box27686_4_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram760_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram772_run (by decide +kernel)

def box27686_4_gram760 : Tree 12 := .split 2 0x75a1a351 3 7 (83676461988377) box27686_4_gram761 box27686_4_gram772
theorem box27686_4_gram760_checked : box27686_4_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram716_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram760_run box27686_4_gram760_left_eq box27686_4_gram760_right_eq box27686_4_gram761_checked box27686_4_gram772_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
