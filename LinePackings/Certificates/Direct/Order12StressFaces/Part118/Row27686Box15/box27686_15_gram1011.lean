module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram1011_run : box27686_15_gram987_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram987_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram987_right

private def box27686_15_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram987_right 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram1011_left : Option (Grid 12) := box27686_15_gram1011_leftRows.map Grid.ofRows
private theorem box27686_15_gram1011_left_eq : splitChild? row27686Orientation.signs box27686_15_gram987_right 0 0 1 7 (-91084123580941) false = box27686_15_gram1011_left := by decide +kernel

private def box27686_15_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram987_right 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram1011_right : Option (Grid 12) := box27686_15_gram1011_rightRows.map Grid.ofRows
private theorem box27686_15_gram1011_right_eq : splitChild? row27686Orientation.signs box27686_15_gram987_right 0 0 1 7 (-91084123580941) true = box27686_15_gram1011_right := by decide +kernel

private def box27686_15_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1011_left.bind (run row27686Orientation.signs 5 0x95745073547197317031))).map Grid.toRows)
private def box27686_15_gram1012_run0 : Option (Grid 12) := box27686_15_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1012_run0_eq : (box27686_15_gram1011_left.bind (run row27686Orientation.signs 5 0x95745073547197317031)) = box27686_15_gram1012_run0 := by decide +kernel

private theorem box27686_15_gram1012_run : box27686_15_gram1011_left.bind (run row27686Orientation.signs 5 0x95745073547197317031) = box27686_15_gram1012_run0 :=
  box27686_15_gram1012_run0_eq

private def box27686_15_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1012_run0 0 0 1 10 (182243996819424) false).map Grid.toRows)
private def box27686_15_gram1012_left : Option (Grid 12) := box27686_15_gram1012_leftRows.map Grid.ofRows
private theorem box27686_15_gram1012_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1012_run0 0 0 1 10 (182243996819424) false = box27686_15_gram1012_left := by decide +kernel

private def box27686_15_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1012_run0 0 0 1 10 (182243996819424) true).map Grid.toRows)
private def box27686_15_gram1012_right : Option (Grid 12) := box27686_15_gram1012_rightRows.map Grid.ofRows
private theorem box27686_15_gram1012_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1012_run0 0 0 1 10 (182243996819424) true = box27686_15_gram1012_right := by decide +kernel

private def box27686_15_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1012_left.bind (run row27686Orientation.signs 12 0x75a35371435143a7547175a35371a34143a775a3a471a351))).map Grid.toRows)
private def box27686_15_gram1013_run0 : Option (Grid 12) := box27686_15_gram1013_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1013_run0_eq : (box27686_15_gram1012_left.bind (run row27686Orientation.signs 12 0x75a35371435143a7547175a35371a34143a775a3a471a351)) = box27686_15_gram1013_run0 := by decide +kernel

private theorem box27686_15_gram1013_run : box27686_15_gram1012_left.bind (run row27686Orientation.signs 12 0x75a35371435143a7547175a35371a34143a775a3a471a351) = box27686_15_gram1013_run0 :=
  box27686_15_gram1013_run0_eq

private def box27686_15_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1013_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram1013_left : Option (Grid 12) := box27686_15_gram1013_leftRows.map Grid.ofRows
private theorem box27686_15_gram1013_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1013_run0 0 0 3 7 (51371721832347) false = box27686_15_gram1013_left := by decide +kernel

private def box27686_15_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1013_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram1013_right : Option (Grid 12) := box27686_15_gram1013_rightRows.map Grid.ofRows
private theorem box27686_15_gram1013_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1013_run0 0 0 3 7 (51371721832347) true = box27686_15_gram1013_right := by decide +kernel

private def box27686_15_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1013_left.bind (run row27686Orientation.signs 15 0x43a775a398408493a27332a0984084a787a380a3a273a051a34150314031))).map Grid.toRows)
private def box27686_15_gram1014_run0 : Option (Grid 12) := box27686_15_gram1014_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1014_run0_eq : (box27686_15_gram1013_left.bind (run row27686Orientation.signs 15 0x43a775a398408493a27332a0984084a787a380a3a273a051a34150314031)) = box27686_15_gram1014_run0 := by decide +kernel

private theorem box27686_15_gram1014_run : box27686_15_gram1013_left.bind (run row27686Orientation.signs 15 0x43a775a398408493a27332a0984084a787a380a3a273a051a34150314031) = box27686_15_gram1014_run0 :=
  box27686_15_gram1014_run0_eq

private def box27686_15_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1014_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram1014_left : Option (Grid 12) := box27686_15_gram1014_leftRows.map Grid.ofRows
private theorem box27686_15_gram1014_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1014_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram1014_left := by decide +kernel

private def box27686_15_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1014_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram1014_right : Option (Grid 12) := box27686_15_gram1014_rightRows.map Grid.ofRows
private theorem box27686_15_gram1014_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1014_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram1014_right := by decide +kernel

private def box27686_15_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1014_left.bind (run row27686Orientation.signs 7 0x71a5a17575a353717351a3417531))).map Grid.toRows)
private def box27686_15_gram1015_run0 : Option (Grid 12) := box27686_15_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1015_run0_eq : (box27686_15_gram1014_left.bind (run row27686Orientation.signs 7 0x71a5a17575a353717351a3417531)) = box27686_15_gram1015_run0 := by decide +kernel

private theorem box27686_15_gram1015_run : box27686_15_gram1014_left.bind (run row27686Orientation.signs 7 0x71a5a17575a353717351a3417531) = box27686_15_gram1015_run0 :=
  box27686_15_gram1015_run0_eq

def box27686_15_gram1015 : Tree 12 := .close 7 0x71a5a17575a353717351a3417531
private theorem box27686_15_gram1015_checked : box27686_15_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1014_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1015_run (by decide +kernel)

private def box27686_15_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1014_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563758621762186b996a561a5a9738273217376a2a62196a032a0a9409740954061a5a67575a390a3a97398739573a2732173a653635260525371705160515431503132a0a940974075a390a3a973a273527363725371403132a0a940974043a761a5a67587a375a390a3a273a073a341403132a0a940a273a47153714371a341703132a0))).map Grid.toRows)
private def box27686_15_gram1016_run0 : Option (Grid 12) := box27686_15_gram1016_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1016_run0_eq : (box27686_15_gram1014_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563758621762186b996a561a5a9738273217376a2a62196a032a0a9409740954061a5a67575a390a3a97398739573a2732173a653635260525371705160515431503132a0a940974075a390a3a973a273527363725371403132a0a940974043a761a5a67587a375a390a3a273a073a341403132a0a940a273a47153714371a341703132a0)) = box27686_15_gram1016_run0 := by decide +kernel

private def box27686_15_gram1016_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1016_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563758621762186b996a561a5a9738273217376a2a62196a032a0a9409740954061a5a67575a390a3a97398739573a2732173a653635260525371705160515431503132a0))).map Grid.toRows)
private def box27686_15_gram1016_run32 : Option (Grid 12) := box27686_15_gram1016_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1016_run32_eq : (box27686_15_gram1016_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563758621762186b996a561a5a9738273217376a2a62196a032a0a9409740954061a5a67575a390a3a97398739573a2732173a653635260525371705160515431503132a0)) = box27686_15_gram1016_run32 := by decide +kernel

private def box27686_15_gram1016_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1016_run32.bind (run row27686Orientation.signs 6 0x63b8b39898b6967563758621))).map Grid.toRows)
private def box27686_15_gram1016_run64 : Option (Grid 12) := box27686_15_gram1016_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1016_run64_eq : (box27686_15_gram1016_run32.bind (run row27686Orientation.signs 6 0x63b8b39898b6967563758621)) = box27686_15_gram1016_run64 := by decide +kernel

private theorem box27686_15_gram1016_run : box27686_15_gram1014_right.bind (run row27686Orientation.signs 70 0x63b8b39898b6967563758621762186b996a561a5a9738273217376a2a62196a032a0a9409740954061a5a67575a390a3a97398739573a2732173a653635260525371705160515431503132a0a940974075a390a3a973a273527363725371403132a0a940974043a761a5a67587a375a390a3a273a073a341403132a0a940a273a47153714371a341703132a0) = box27686_15_gram1016_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x63b8b39898b6967563758621762186b996a561a5a9738273217376a2a62196a032a0a9409740954061a5a67575a390a3a97398739573a2732173a653635260525371705160515431503132a0a940974075a390a3a973a273527363725371403132a0a940974043a761a5a67587a375a390a3a273a073a341403132a0a940a273a47153714371a341703132a0 box27686_15_gram1016_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x63b8b39898b6967563758621762186b996a561a5a9738273217376a2a62196a032a0a9409740954061a5a67575a390a3a97398739573a2732173a653635260525371705160515431503132a0 box27686_15_gram1016_run32_eq (box27686_15_gram1016_run64_eq))

def box27686_15_gram1016 : Tree 12 := .close 70 0x63b8b39898b6967563758621762186b996a561a5a9738273217376a2a62196a032a0a9409740954061a5a67575a390a3a97398739573a2732173a653635260525371705160515431503132a0a940974075a390a3a973a273527363725371403132a0a940974043a761a5a67587a375a390a3a273a073a341403132a0a940a273a47153714371a341703132a0
private theorem box27686_15_gram1016_checked : box27686_15_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1014_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1016_run (by decide +kernel)

def box27686_15_gram1014 : Tree 12 := .split 15 0x43a775a398408493a27332a0984084a787a380a3a273a051a34150314031 1 7 (-102650048262245) box27686_15_gram1015 box27686_15_gram1016
private theorem box27686_15_gram1014_checked : box27686_15_gram1014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1013_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1014_run box27686_15_gram1014_left_eq box27686_15_gram1014_right_eq box27686_15_gram1015_checked box27686_15_gram1016_checked

private def box27686_15_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1013_right.bind (run row27686Orientation.signs 16 0xa57353717351a341753171a5a475a3754375a17575a354715371a34175315431))).map Grid.toRows)
private def box27686_15_gram1017_run0 : Option (Grid 12) := box27686_15_gram1017_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1017_run0_eq : (box27686_15_gram1013_right.bind (run row27686Orientation.signs 16 0xa57353717351a341753171a5a475a3754375a17575a354715371a34175315431)) = box27686_15_gram1017_run0 := by decide +kernel

private theorem box27686_15_gram1017_run : box27686_15_gram1013_right.bind (run row27686Orientation.signs 16 0xa57353717351a341753171a5a475a3754375a17575a354715371a34175315431) = box27686_15_gram1017_run0 :=
  box27686_15_gram1017_run0_eq

def box27686_15_gram1017 : Tree 12 := .close 16 0xa57353717351a341753171a5a475a3754375a17575a354715371a34175315431
private theorem box27686_15_gram1017_checked : box27686_15_gram1017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1013_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1017_run (by decide +kernel)

def box27686_15_gram1013 : Tree 12 := .split 12 0x75a35371435143a7547175a35371a34143a775a3a471a351 3 7 (51371721832347) box27686_15_gram1014 box27686_15_gram1017
private theorem box27686_15_gram1013_checked : box27686_15_gram1013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1012_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1013_run box27686_15_gram1013_left_eq box27686_15_gram1013_right_eq box27686_15_gram1014_checked box27686_15_gram1017_checked

private def box27686_15_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1012_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_15_gram1018_run0 : Option (Grid 12) := box27686_15_gram1018_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1018_run0_eq : (box27686_15_gram1012_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_15_gram1018_run0 := by decide +kernel

private theorem box27686_15_gram1018_run : box27686_15_gram1012_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_15_gram1018_run0 :=
  box27686_15_gram1018_run0_eq

def box27686_15_gram1018 : Tree 12 := .close 1 0xa031
private theorem box27686_15_gram1018_checked : box27686_15_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1012_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1018_run (by decide +kernel)

def box27686_15_gram1012 : Tree 12 := .split 5 0x95745073547197317031 1 10 (182243996819424) box27686_15_gram1013 box27686_15_gram1018
private theorem box27686_15_gram1012_checked : box27686_15_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1011_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1012_run box27686_15_gram1012_left_eq box27686_15_gram1012_right_eq box27686_15_gram1013_checked box27686_15_gram1018_checked

private def box27686_15_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1011_right.bind (run row27686Orientation.signs 3 0x923095415471))).map Grid.toRows)
private def box27686_15_gram1019_run0 : Option (Grid 12) := box27686_15_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1019_run0_eq : (box27686_15_gram1011_right.bind (run row27686Orientation.signs 3 0x923095415471)) = box27686_15_gram1019_run0 := by decide +kernel

private theorem box27686_15_gram1019_run : box27686_15_gram1011_right.bind (run row27686Orientation.signs 3 0x923095415471) = box27686_15_gram1019_run0 :=
  box27686_15_gram1019_run0_eq

private def box27686_15_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1019_run0 0 0 1 10 (182346746994159) false).map Grid.toRows)
private def box27686_15_gram1019_left : Option (Grid 12) := box27686_15_gram1019_leftRows.map Grid.ofRows
private theorem box27686_15_gram1019_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1019_run0 0 0 1 10 (182346746994159) false = box27686_15_gram1019_left := by decide +kernel

private def box27686_15_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1019_run0 0 0 1 10 (182346746994159) true).map Grid.toRows)
private def box27686_15_gram1019_right : Option (Grid 12) := box27686_15_gram1019_rightRows.map Grid.ofRows
private theorem box27686_15_gram1019_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1019_run0 0 0 1 10 (182346746994159) true = box27686_15_gram1019_right := by decide +kernel

private def box27686_15_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1019_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_15_gram1020_run0 : Option (Grid 12) := box27686_15_gram1020_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1020_run0_eq : (box27686_15_gram1019_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_15_gram1020_run0 := by decide +kernel

private theorem box27686_15_gram1020_run : box27686_15_gram1019_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_15_gram1020_run0 :=
  box27686_15_gram1020_run0_eq

private def box27686_15_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1020_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram1020_left : Option (Grid 12) := box27686_15_gram1020_leftRows.map Grid.ofRows
private theorem box27686_15_gram1020_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1020_run0 0 0 3 7 (51371721832347) false = box27686_15_gram1020_left := by decide +kernel

private def box27686_15_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1020_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram1020_right : Option (Grid 12) := box27686_15_gram1020_rightRows.map Grid.ofRows
private theorem box27686_15_gram1020_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1020_run0 0 0 3 7 (51371721832347) true = box27686_15_gram1020_right := by decide +kernel

private def box27686_15_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1020_left.bind (run row27686Orientation.signs 13 0x43a7a341403143a787a375a3a34143a7a34143a7a34143a7a341))).map Grid.toRows)
private def box27686_15_gram1021_run0 : Option (Grid 12) := box27686_15_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1021_run0_eq : (box27686_15_gram1020_left.bind (run row27686Orientation.signs 13 0x43a7a341403143a787a375a3a34143a7a34143a7a34143a7a341)) = box27686_15_gram1021_run0 := by decide +kernel

private theorem box27686_15_gram1021_run : box27686_15_gram1020_left.bind (run row27686Orientation.signs 13 0x43a7a341403143a787a375a3a34143a7a34143a7a34143a7a341) = box27686_15_gram1021_run0 :=
  box27686_15_gram1021_run0_eq

private def box27686_15_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1021_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram1021_left : Option (Grid 12) := box27686_15_gram1021_leftRows.map Grid.ofRows
private theorem box27686_15_gram1021_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1021_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram1021_left := by decide +kernel

private def box27686_15_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1021_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram1021_right : Option (Grid 12) := box27686_15_gram1021_rightRows.map Grid.ofRows
private theorem box27686_15_gram1021_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1021_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram1021_right := by decide +kernel

private def box27686_15_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1021_left.bind (run row27686Orientation.signs 32 0x63b8b39898b663758621762186b996b898b66175987396718621762186b996b861a576929671a6218621974086b961a596a392a38193a973987376a2635296719031a621a9409740914061a55273914376a290314031a62143a761a5a62161a5a67587a375a3a2738273a073a653914363525371a341914043a787a375a35273217363725371a34140313270984084a743a775a38073a471637153719741a34170319140))).map Grid.toRows)
private def box27686_15_gram1022_run0 : Option (Grid 12) := box27686_15_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1022_run0_eq : (box27686_15_gram1021_left.bind (run row27686Orientation.signs 32 0x63b8b39898b663758621762186b996b898b66175987396718621762186b996b861a576929671a6218621974086b961a596a392a38193a973987376a2635296719031a621a9409740914061a55273914376a290314031a62143a761a5a62161a5a67587a375a3a2738273a073a653914363525371a341914043a787a375a35273217363725371a34140313270984084a743a775a38073a471637153719741a34170319140)) = box27686_15_gram1022_run0 := by decide +kernel

private def box27686_15_gram1022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1022_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b663758621762186b996b898b66175987396718621762186b996b861a576929671a6218621974086b961a596a392a38193a973987376a2635296719031a621a9409740914061a55273914376a290314031a62143a761a5a62161a5a67587a3))).map Grid.toRows)
private def box27686_15_gram1022_run32 : Option (Grid 12) := box27686_15_gram1022_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1022_run32_eq : (box27686_15_gram1022_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b663758621762186b996b898b66175987396718621762186b996b861a576929671a6218621974086b961a596a392a38193a973987376a2635296719031a621a9409740914061a55273914376a290314031a62143a761a5a62161a5a67587a3)) = box27686_15_gram1022_run32 := by decide +kernel

private def box27686_15_gram1022_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1022_run32.bind (run row27686Orientation.signs 18 0x63b8b39898b663758621762186b996b898b66175987396718621762186b996b861a57692))).map Grid.toRows)
private def box27686_15_gram1022_run64 : Option (Grid 12) := box27686_15_gram1022_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1022_run64_eq : (box27686_15_gram1022_run32.bind (run row27686Orientation.signs 18 0x63b8b39898b663758621762186b996b898b66175987396718621762186b996b861a57692)) = box27686_15_gram1022_run64 := by decide +kernel

private theorem box27686_15_gram1022_run : box27686_15_gram1021_left.bind (run row27686Orientation.signs 82 0x63b8b39898b663758621762186b996b898b66175987396718621762186b996b861a576929671a6218621974086b961a596a392a38193a973987376a2635296719031a621a9409740914061a55273914376a290314031a62143a761a5a62161a5a67587a375a3a2738273a073a653914363525371a341914043a787a375a35273217363725371a34140313270984084a743a775a38073a471637153719741a34170319140) = box27686_15_gram1022_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x63b8b39898b663758621762186b996b898b66175987396718621762186b996b861a576929671a6218621974086b961a596a392a38193a973987376a2635296719031a621a9409740914061a55273914376a290314031a62143a761a5a62161a5a67587a375a3a2738273a073a653914363525371a341914043a787a375a35273217363725371a34140313270984084a743a775a38073a471637153719741a34170319140 box27686_15_gram1022_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x63b8b39898b663758621762186b996b898b66175987396718621762186b996b861a576929671a6218621974086b961a596a392a38193a973987376a2635296719031a621a9409740914061a55273914376a290314031a62143a761a5a62161a5a67587a3 box27686_15_gram1022_run32_eq (box27686_15_gram1022_run64_eq))

def box27686_15_gram1022 : Tree 12 := .close 82 0x63b8b39898b663758621762186b996b898b66175987396718621762186b996b861a576929671a6218621974086b961a596a392a38193a973987376a2635296719031a621a9409740914061a55273914376a290314031a62143a761a5a62161a5a67587a375a3a2738273a073a653914363525371a341914043a787a375a35273217363725371a34140313270984084a743a775a38073a471637153719741a34170319140
private theorem box27686_15_gram1022_checked : box27686_15_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1021_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1022_run (by decide +kernel)

private def box27686_15_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1021_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b921a7617597a390a39873a2738273217382a19671762132a0a9409740914021a761a5a67597a375a390a3a2732173769296725371a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6536352537132a0a940984087a375a3a2735273637284715371a3414031327084a7a073807391439043a07287a1a471a37143717031))).map Grid.toRows)
private def box27686_15_gram1023_run0 : Option (Grid 12) := box27686_15_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1023_run0_eq : (box27686_15_gram1021_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b921a7617597a390a39873a2738273217382a19671762132a0a9409740914021a761a5a67597a375a390a3a2732173769296725371a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6536352537132a0a940984087a375a3a2735273637284715371a3414031327084a7a073807391439043a07287a1a471a37143717031)) = box27686_15_gram1023_run0 := by decide +kernel

private def box27686_15_gram1023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1023_run0.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b921a7617597a390a39873a2738273217382a19671762132a0a9409740914021a761a5a67597a375a390a3a2732173769296725371a62192a032a0a940974021a761a5a67597a3))).map Grid.toRows)
private def box27686_15_gram1023_run32 : Option (Grid 12) := box27686_15_gram1023_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1023_run32_eq : (box27686_15_gram1023_run0.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b921a7617597a390a39873a2738273217382a19671762132a0a9409740914021a761a5a67597a375a390a3a2732173769296725371a62192a032a0a940974021a761a5a67597a3)) = box27686_15_gram1023_run32 := by decide +kernel

private def box27686_15_gram1023_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1023_run32.bind (run row27686Orientation.signs 11 0x96b898b69873967186217621974086b921a7617597a3))).map Grid.toRows)
private def box27686_15_gram1023_run64 : Option (Grid 12) := box27686_15_gram1023_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1023_run64_eq : (box27686_15_gram1023_run32.bind (run row27686Orientation.signs 11 0x96b898b69873967186217621974086b921a7617597a3)) = box27686_15_gram1023_run64 := by decide +kernel

private theorem box27686_15_gram1023_run : box27686_15_gram1021_right.bind (run row27686Orientation.signs 75 0x96b898b69873967186217621974086b921a7617597a390a39873a2738273217382a19671762132a0a9409740914021a761a5a67597a375a390a3a2732173769296725371a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6536352537132a0a940984087a375a3a2735273637284715371a3414031327084a7a073807391439043a07287a1a471a37143717031) = box27686_15_gram1023_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x96b898b69873967186217621974086b921a7617597a390a39873a2738273217382a19671762132a0a9409740914021a761a5a67597a375a390a3a2732173769296725371a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6536352537132a0a940984087a375a3a2735273637284715371a3414031327084a7a073807391439043a07287a1a471a37143717031 box27686_15_gram1023_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x96b898b69873967186217621974086b921a7617597a390a39873a2738273217382a19671762132a0a9409740914021a761a5a67597a375a390a3a2732173769296725371a62192a032a0a940974021a761a5a67597a3 box27686_15_gram1023_run32_eq (box27686_15_gram1023_run64_eq))

def box27686_15_gram1023 : Tree 12 := .close 75 0x96b898b69873967186217621974086b921a7617597a390a39873a2738273217382a19671762132a0a9409740914021a761a5a67597a375a390a3a2732173769296725371a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6536352537132a0a940984087a375a3a2735273637284715371a3414031327084a7a073807391439043a07287a1a471a37143717031
private theorem box27686_15_gram1023_checked : box27686_15_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1021_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1023_run (by decide +kernel)

def box27686_15_gram1021 : Tree 12 := .split 13 0x43a7a341403143a787a375a3a34143a7a34143a7a34143a7a341 1 7 (-79518198899638) box27686_15_gram1022 box27686_15_gram1023
private theorem box27686_15_gram1021_checked : box27686_15_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1020_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1021_run box27686_15_gram1021_left_eq box27686_15_gram1021_right_eq box27686_15_gram1022_checked box27686_15_gram1023_checked

private def box27686_15_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1020_right.bind (run row27686Orientation.signs 17 0x403184a743a787a380a3a273a34143a7a34143a79753a051a3413270507353717031))).map Grid.toRows)
private def box27686_15_gram1024_run0 : Option (Grid 12) := box27686_15_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1024_run0_eq : (box27686_15_gram1020_right.bind (run row27686Orientation.signs 17 0x403184a743a787a380a3a273a34143a7a34143a79753a051a3413270507353717031)) = box27686_15_gram1024_run0 := by decide +kernel

private theorem box27686_15_gram1024_run : box27686_15_gram1020_right.bind (run row27686Orientation.signs 17 0x403184a743a787a380a3a273a34143a7a34143a79753a051a3413270507353717031) = box27686_15_gram1024_run0 :=
  box27686_15_gram1024_run0_eq

private def box27686_15_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1024_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram1024_left : Option (Grid 12) := box27686_15_gram1024_leftRows.map Grid.ofRows
private theorem box27686_15_gram1024_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1024_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram1024_left := by decide +kernel

private def box27686_15_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1024_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram1024_right : Option (Grid 12) := box27686_15_gram1024_rightRows.map Grid.ofRows
private theorem box27686_15_gram1024_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1024_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram1024_right := by decide +kernel

private def box27686_15_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1024_left.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b66175827396718621762132a086b996756175819398739573a273827321739671762132a09740954061a575a376a25371a051705154315031a62161a5a2732173a62132a061a5a62161a5a67575a3a2732173a6536352537132a0a2735273914032a787a375a39143904363725371a34140313270984084a743a787a375a38493807376a2a471a3715371437170319840))).map Grid.toRows)
private def box27686_15_gram1025_run0 : Option (Grid 12) := box27686_15_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1025_run0_eq : (box27686_15_gram1024_left.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b66175827396718621762132a086b996756175819398739573a273827321739671762132a09740954061a575a376a25371a051705154315031a62161a5a2732173a62132a061a5a62161a5a67575a3a2732173a6536352537132a0a2735273914032a787a375a39143904363725371a34140313270984084a743a787a375a38493807376a2a471a3715371437170319840)) = box27686_15_gram1025_run0 := by decide +kernel

private def box27686_15_gram1025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1025_run0.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b66175827396718621762132a086b996756175819398739573a273827321739671762132a09740954061a575a376a25371a051705154315031a62161a5a2732173a62132a061a5a62161a5a67575a3a273))).map Grid.toRows)
private def box27686_15_gram1025_run32 : Option (Grid 12) := box27686_15_gram1025_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1025_run32_eq : (box27686_15_gram1025_run0.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b66175827396718621762132a086b996756175819398739573a273827321739671762132a09740954061a575a376a25371a051705154315031a62161a5a2732173a62132a061a5a62161a5a67575a3a273)) = box27686_15_gram1025_run32 := by decide +kernel

private def box27686_15_gram1025_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1025_run32.bind (run row27686Orientation.signs 14 0x81628691826186b996b898b66175827396718621762132a086b99675))).map Grid.toRows)
private def box27686_15_gram1025_run64 : Option (Grid 12) := box27686_15_gram1025_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1025_run64_eq : (box27686_15_gram1025_run32.bind (run row27686Orientation.signs 14 0x81628691826186b996b898b66175827396718621762132a086b99675)) = box27686_15_gram1025_run64 := by decide +kernel

private theorem box27686_15_gram1025_run : box27686_15_gram1024_left.bind (run row27686Orientation.signs 78 0x81628691826186b996b898b66175827396718621762132a086b996756175819398739573a273827321739671762132a09740954061a575a376a25371a051705154315031a62161a5a2732173a62132a061a5a62161a5a67575a3a2732173a6536352537132a0a2735273914032a787a375a39143904363725371a34140313270984084a743a787a375a38493807376a2a471a3715371437170319840) = box27686_15_gram1025_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x81628691826186b996b898b66175827396718621762132a086b996756175819398739573a273827321739671762132a09740954061a575a376a25371a051705154315031a62161a5a2732173a62132a061a5a62161a5a67575a3a2732173a6536352537132a0a2735273914032a787a375a39143904363725371a34140313270984084a743a787a375a38493807376a2a471a3715371437170319840 box27686_15_gram1025_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x81628691826186b996b898b66175827396718621762132a086b996756175819398739573a273827321739671762132a09740954061a575a376a25371a051705154315031a62161a5a2732173a62132a061a5a62161a5a67575a3a273 box27686_15_gram1025_run32_eq (box27686_15_gram1025_run64_eq))

def box27686_15_gram1025 : Tree 12 := .close 78 0x81628691826186b996b898b66175827396718621762132a086b996756175819398739573a273827321739671762132a09740954061a575a376a25371a051705154315031a62161a5a2732173a62132a061a5a62161a5a67575a3a2732173a6536352537132a0a2735273914032a787a375a39143904363725371a34140313270984084a743a787a375a38493807376a2a471a3715371437170319840
private theorem box27686_15_gram1025_checked : box27686_15_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1024_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1025_run (by decide +kernel)

private def box27686_15_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1024_right.bind (run row27686Orientation.signs 32 0x86b996b898b661758193967182618621762186b996b898b661758273217396718621762132a086b921a7617597a381939873a273827396717621a9409740914061a597a390a3217376a2a62132a0a94061a590a3a62161a5a62161a5a0515031a62121a761a5a273a62132a0a940984021a761a5a67575a390a380a3a2732173a65363525371a051503132a0a94075a3a273527384715371a051503132a032a787a375a390a3a273914363725371a34140313270a94084a743a7a073807376a2a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_15_gram1026_run0 : Option (Grid 12) := box27686_15_gram1026_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1026_run0_eq : (box27686_15_gram1024_right.bind (run row27686Orientation.signs 32 0x86b996b898b661758193967182618621762186b996b898b661758273217396718621762132a086b921a7617597a381939873a273827396717621a9409740914061a597a390a3217376a2a62132a0a94061a590a3a62161a5a62161a5a0515031a62121a761a5a273a62132a0a940984021a761a5a67575a390a380a3a2732173a65363525371a051503132a0a94075a3a273527384715371a051503132a032a787a375a390a3a273914363725371a34140313270a94084a743a7a073807376a2a07287a175a1a471a37143717031)) = box27686_15_gram1026_run0 := by decide +kernel

private def box27686_15_gram1026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1026_run0.bind (run row27686Orientation.signs 32 0x86b996b898b661758193967182618621762186b996b898b661758273217396718621762132a086b921a7617597a381939873a273827396717621a9409740914061a597a390a3217376a2a62132a0a94061a590a3a62161a5a62161a5a0515031a62121a761a5a273a62132a0a940984021a761a5a67575a390a380a3a2732173a65363525371a051503132a0a940))).map Grid.toRows)
private def box27686_15_gram1026_run32 : Option (Grid 12) := box27686_15_gram1026_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1026_run32_eq : (box27686_15_gram1026_run0.bind (run row27686Orientation.signs 32 0x86b996b898b661758193967182618621762186b996b898b661758273217396718621762132a086b921a7617597a381939873a273827396717621a9409740914061a597a390a3217376a2a62132a0a94061a590a3a62161a5a62161a5a0515031a62121a761a5a273a62132a0a940984021a761a5a67575a390a380a3a2732173a65363525371a051503132a0a940)) = box27686_15_gram1026_run32 := by decide +kernel

private def box27686_15_gram1026_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1026_run32.bind (run row27686Orientation.signs 32 0x86b996b898b661758193967182618621762186b996b898b661758273217396718621762132a086b921a7617597a381939873a273827396717621a9409740914061a597a390a3217376a2a62132a0))).map Grid.toRows)
private def box27686_15_gram1026_run64 : Option (Grid 12) := box27686_15_gram1026_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1026_run64_eq : (box27686_15_gram1026_run32.bind (run row27686Orientation.signs 32 0x86b996b898b661758193967182618621762186b996b898b661758273217396718621762132a086b921a7617597a381939873a273827396717621a9409740914061a597a390a3217376a2a62132a0)) = box27686_15_gram1026_run64 := by decide +kernel

private def box27686_15_gram1026_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1026_run64.bind (run row27686Orientation.signs 7 0x86b996b898b66175819396718261))).map Grid.toRows)
private def box27686_15_gram1026_run96 : Option (Grid 12) := box27686_15_gram1026_run96Rows.map Grid.ofRows
private theorem box27686_15_gram1026_run96_eq : (box27686_15_gram1026_run64.bind (run row27686Orientation.signs 7 0x86b996b898b66175819396718261)) = box27686_15_gram1026_run96 := by decide +kernel

private theorem box27686_15_gram1026_run : box27686_15_gram1024_right.bind (run row27686Orientation.signs 103 0x86b996b898b661758193967182618621762186b996b898b661758273217396718621762132a086b921a7617597a381939873a273827396717621a9409740914061a597a390a3217376a2a62132a0a94061a590a3a62161a5a62161a5a0515031a62121a761a5a273a62132a0a940984021a761a5a67575a390a380a3a2732173a65363525371a051503132a0a94075a3a273527384715371a051503132a032a787a375a390a3a273914363725371a34140313270a94084a743a7a073807376a2a07287a175a1a471a37143717031) = box27686_15_gram1026_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x86b996b898b661758193967182618621762186b996b898b661758273217396718621762132a086b921a7617597a381939873a273827396717621a9409740914061a597a390a3217376a2a62132a0a94061a590a3a62161a5a62161a5a0515031a62121a761a5a273a62132a0a940984021a761a5a67575a390a380a3a2732173a65363525371a051503132a0a94075a3a273527384715371a051503132a032a787a375a390a3a273914363725371a34140313270a94084a743a7a073807376a2a07287a175a1a471a37143717031 box27686_15_gram1026_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x86b996b898b661758193967182618621762186b996b898b661758273217396718621762132a086b921a7617597a381939873a273827396717621a9409740914061a597a390a3217376a2a62132a0a94061a590a3a62161a5a62161a5a0515031a62121a761a5a273a62132a0a940984021a761a5a67575a390a380a3a2732173a65363525371a051503132a0a940 box27686_15_gram1026_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x86b996b898b661758193967182618621762186b996b898b661758273217396718621762132a086b921a7617597a381939873a273827396717621a9409740914061a597a390a3217376a2a62132a0 box27686_15_gram1026_run64_eq (box27686_15_gram1026_run96_eq)))

private def box27686_15_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1026_run96 0 0 1 10 (171413209331460) false).map Grid.toRows)
private def box27686_15_gram1026_left : Option (Grid 12) := box27686_15_gram1026_leftRows.map Grid.ofRows
private theorem box27686_15_gram1026_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1026_run96 0 0 1 10 (171413209331460) false = box27686_15_gram1026_left := by decide +kernel

private def box27686_15_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1026_run96 0 0 1 10 (171413209331460) true).map Grid.toRows)
private def box27686_15_gram1026_right : Option (Grid 12) := box27686_15_gram1026_rightRows.map Grid.ofRows
private theorem box27686_15_gram1026_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1026_run96 0 0 1 10 (171413209331460) true = box27686_15_gram1026_right := by decide +kernel

private def box27686_15_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1026_left.bind (run row27686Orientation.signs 2 0x86918621))).map Grid.toRows)
private def box27686_15_gram1027_run0 : Option (Grid 12) := box27686_15_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1027_run0_eq : (box27686_15_gram1026_left.bind (run row27686Orientation.signs 2 0x86918621)) = box27686_15_gram1027_run0 := by decide +kernel

private theorem box27686_15_gram1027_run : box27686_15_gram1026_left.bind (run row27686Orientation.signs 2 0x86918621) = box27686_15_gram1027_run0 :=
  box27686_15_gram1027_run0_eq

def box27686_15_gram1027 : Tree 12 := .close 2 0x86918621
private theorem box27686_15_gram1027_checked : box27686_15_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1026_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1027_run (by decide +kernel)

private def box27686_15_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1026_right.bind (run row27686Orientation.signs 2 0x86918621))).map Grid.toRows)
private def box27686_15_gram1028_run0 : Option (Grid 12) := box27686_15_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1028_run0_eq : (box27686_15_gram1026_right.bind (run row27686Orientation.signs 2 0x86918621)) = box27686_15_gram1028_run0 := by decide +kernel

private theorem box27686_15_gram1028_run : box27686_15_gram1026_right.bind (run row27686Orientation.signs 2 0x86918621) = box27686_15_gram1028_run0 :=
  box27686_15_gram1028_run0_eq

def box27686_15_gram1028 : Tree 12 := .close 2 0x86918621
private theorem box27686_15_gram1028_checked : box27686_15_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1026_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1028_run (by decide +kernel)

def box27686_15_gram1026 : Tree 12 := .split 103 0x86b996b898b661758193967182618621762186b996b898b661758273217396718621762132a086b921a7617597a381939873a273827396717621a9409740914061a597a390a3217376a2a62132a0a94061a590a3a62161a5a62161a5a0515031a62121a761a5a273a62132a0a940984021a761a5a67575a390a380a3a2732173a65363525371a051503132a0a94075a3a273527384715371a051503132a032a787a375a390a3a273914363725371a34140313270a94084a743a7a073807376a2a07287a175a1a471a37143717031 1 10 (171413209331460) box27686_15_gram1027 box27686_15_gram1028
private theorem box27686_15_gram1026_checked : box27686_15_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1024_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1026_run box27686_15_gram1026_left_eq box27686_15_gram1026_right_eq box27686_15_gram1027_checked box27686_15_gram1028_checked

def box27686_15_gram1024 : Tree 12 := .split 17 0x403184a743a787a380a3a273a34143a7a34143a79753a051a3413270507353717031 1 7 (-79518198899638) box27686_15_gram1025 box27686_15_gram1026
private theorem box27686_15_gram1024_checked : box27686_15_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1020_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1024_run box27686_15_gram1024_left_eq box27686_15_gram1024_right_eq box27686_15_gram1025_checked box27686_15_gram1026_checked

def box27686_15_gram1020 : Tree 12 := .split 2 0x75a1a471 3 7 (51371721832347) box27686_15_gram1021 box27686_15_gram1024
private theorem box27686_15_gram1020_checked : box27686_15_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1019_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1020_run box27686_15_gram1020_left_eq box27686_15_gram1020_right_eq box27686_15_gram1021_checked box27686_15_gram1024_checked

private def box27686_15_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1019_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_15_gram1029_run0 : Option (Grid 12) := box27686_15_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1029_run0_eq : (box27686_15_gram1019_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_15_gram1029_run0 := by decide +kernel

private theorem box27686_15_gram1029_run : box27686_15_gram1019_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_15_gram1029_run0 :=
  box27686_15_gram1029_run0_eq

def box27686_15_gram1029 : Tree 12 := .close 1 0xa031
private theorem box27686_15_gram1029_checked : box27686_15_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1019_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1029_run (by decide +kernel)

def box27686_15_gram1019 : Tree 12 := .split 3 0x923095415471 1 10 (182346746994159) box27686_15_gram1020 box27686_15_gram1029
private theorem box27686_15_gram1019_checked : box27686_15_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1011_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1019_run box27686_15_gram1019_left_eq box27686_15_gram1019_right_eq box27686_15_gram1020_checked box27686_15_gram1029_checked

def box27686_15_gram1011 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram1012 box27686_15_gram1019
theorem box27686_15_gram1011_checked : box27686_15_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram987_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1011_run box27686_15_gram1011_left_eq box27686_15_gram1011_right_eq box27686_15_gram1012_checked box27686_15_gram1019_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
