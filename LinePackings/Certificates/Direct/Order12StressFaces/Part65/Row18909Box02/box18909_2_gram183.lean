module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

/-! # Gram checks for row 18909 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_2_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram182_left.bind (run row18909Orientation.signs 3 0x659392539532))).map Grid.toRows)
private def box18909_2_gram183_run0 : Option (Grid 12) := box18909_2_gram183_run0Rows.map Grid.ofRows
private theorem box18909_2_gram183_run0_eq : (box18909_2_gram182_left.bind (run row18909Orientation.signs 3 0x659392539532)) = box18909_2_gram183_run0 := by decide +kernel

private theorem box18909_2_gram183_run : box18909_2_gram182_left.bind (run row18909Orientation.signs 3 0x659392539532) = box18909_2_gram183_run0 :=
  box18909_2_gram183_run0_eq

private def box18909_2_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram183_run0 0 0 5 9 (163560169299923) false).map Grid.toRows)
private def box18909_2_gram183_left : Option (Grid 12) := box18909_2_gram183_leftRows.map Grid.ofRows
private theorem box18909_2_gram183_left_eq : splitChild? row18909Orientation.signs box18909_2_gram183_run0 0 0 5 9 (163560169299923) false = box18909_2_gram183_left := by decide +kernel

private def box18909_2_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram183_run0 0 0 5 9 (163560169299923) true).map Grid.toRows)
private def box18909_2_gram183_right : Option (Grid 12) := box18909_2_gram183_rightRows.map Grid.ofRows
private theorem box18909_2_gram183_right_eq : splitChild? row18909Orientation.signs box18909_2_gram183_run0 0 0 5 9 (163560169299923) true = box18909_2_gram183_right := by decide +kernel

private def box18909_2_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram183_left.bind (run row18909Orientation.signs 4 0x6395a19570939051))).map Grid.toRows)
private def box18909_2_gram184_run0 : Option (Grid 12) := box18909_2_gram184_run0Rows.map Grid.ofRows
private theorem box18909_2_gram184_run0_eq : (box18909_2_gram183_left.bind (run row18909Orientation.signs 4 0x6395a19570939051)) = box18909_2_gram184_run0 := by decide +kernel

private theorem box18909_2_gram184_run : box18909_2_gram183_left.bind (run row18909Orientation.signs 4 0x6395a19570939051) = box18909_2_gram184_run0 :=
  box18909_2_gram184_run0_eq

private def box18909_2_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram184_run0 0 0 1 9 (109390982763004) false).map Grid.toRows)
private def box18909_2_gram184_left : Option (Grid 12) := box18909_2_gram184_leftRows.map Grid.ofRows
private theorem box18909_2_gram184_left_eq : splitChild? row18909Orientation.signs box18909_2_gram184_run0 0 0 1 9 (109390982763004) false = box18909_2_gram184_left := by decide +kernel

private def box18909_2_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram184_run0 0 0 1 9 (109390982763004) true).map Grid.toRows)
private def box18909_2_gram184_right : Option (Grid 12) := box18909_2_gram184_rightRows.map Grid.ofRows
private theorem box18909_2_gram184_right_eq : splitChild? row18909Orientation.signs box18909_2_gram184_run0 0 0 1 9 (109390982763004) true = box18909_2_gram184_right := by decide +kernel

private def box18909_2_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram184_left.bind (run row18909Orientation.signs 23 0xa093a073a352a397a293a971a951a397a195a971a951a321a195a971a4714251a195759174915491a971a9519051))).map Grid.toRows)
private def box18909_2_gram185_run0 : Option (Grid 12) := box18909_2_gram185_run0Rows.map Grid.ofRows
private theorem box18909_2_gram185_run0_eq : (box18909_2_gram184_left.bind (run row18909Orientation.signs 23 0xa093a073a352a397a293a971a951a397a195a971a951a321a195a971a4714251a195759174915491a971a9519051)) = box18909_2_gram185_run0 := by decide +kernel

private theorem box18909_2_gram185_run : box18909_2_gram184_left.bind (run row18909Orientation.signs 23 0xa093a073a352a397a293a971a951a397a195a971a951a321a195a971a4714251a195759174915491a971a9519051) = box18909_2_gram185_run0 :=
  box18909_2_gram185_run0_eq

private def box18909_2_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram185_run0 0 0 3 9 (-86682027774671) false).map Grid.toRows)
private def box18909_2_gram185_left : Option (Grid 12) := box18909_2_gram185_leftRows.map Grid.ofRows
private theorem box18909_2_gram185_left_eq : splitChild? row18909Orientation.signs box18909_2_gram185_run0 0 0 3 9 (-86682027774671) false = box18909_2_gram185_left := by decide +kernel

private def box18909_2_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram185_run0 0 0 3 9 (-86682027774671) true).map Grid.toRows)
private def box18909_2_gram185_right : Option (Grid 12) := box18909_2_gram185_rightRows.map Grid.ofRows
private theorem box18909_2_gram185_right_eq : splitChild? row18909Orientation.signs box18909_2_gram185_run0 0 0 3 9 (-86682027774671) true = box18909_2_gram185_right := by decide +kernel

private def box18909_2_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram185_left.bind (run row18909Orientation.signs 7 0x52a3a253a352a231a397539775a1))).map Grid.toRows)
private def box18909_2_gram186_run0 : Option (Grid 12) := box18909_2_gram186_run0Rows.map Grid.ofRows
private theorem box18909_2_gram186_run0_eq : (box18909_2_gram185_left.bind (run row18909Orientation.signs 7 0x52a3a253a352a231a397539775a1)) = box18909_2_gram186_run0 := by decide +kernel

private theorem box18909_2_gram186_run : box18909_2_gram185_left.bind (run row18909Orientation.signs 7 0x52a3a253a352a231a397539775a1) = box18909_2_gram186_run0 :=
  box18909_2_gram186_run0_eq

def box18909_2_gram186 : Tree 12 := .close 7 0x52a3a253a352a231a397539775a1
private theorem box18909_2_gram186_checked : box18909_2_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram185_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram186_run (by decide +kernel)

private def box18909_2_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram185_right.bind (run row18909Orientation.signs 25 0x75a1a480a840a195a973a352a052a271a031a39772a5a29372936152653275a1a4917291a95172516390a195759392539031))).map Grid.toRows)
private def box18909_2_gram187_run0 : Option (Grid 12) := box18909_2_gram187_run0Rows.map Grid.ofRows
private theorem box18909_2_gram187_run0_eq : (box18909_2_gram185_right.bind (run row18909Orientation.signs 25 0x75a1a480a840a195a973a352a052a271a031a39772a5a29372936152653275a1a4917291a95172516390a195759392539031)) = box18909_2_gram187_run0 := by decide +kernel

private theorem box18909_2_gram187_run : box18909_2_gram185_right.bind (run row18909Orientation.signs 25 0x75a1a480a840a195a973a352a052a271a031a39772a5a29372936152653275a1a4917291a95172516390a195759392539031) = box18909_2_gram187_run0 :=
  box18909_2_gram187_run0_eq

private def box18909_2_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram187_run0 0 0 5 9 (145477026875659) false).map Grid.toRows)
private def box18909_2_gram187_left : Option (Grid 12) := box18909_2_gram187_leftRows.map Grid.ofRows
private theorem box18909_2_gram187_left_eq : splitChild? row18909Orientation.signs box18909_2_gram187_run0 0 0 5 9 (145477026875659) false = box18909_2_gram187_left := by decide +kernel

private def box18909_2_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram187_run0 0 0 5 9 (145477026875659) true).map Grid.toRows)
private def box18909_2_gram187_right : Option (Grid 12) := box18909_2_gram187_rightRows.map Grid.ofRows
private theorem box18909_2_gram187_right_eq : splitChild? row18909Orientation.signs box18909_2_gram187_run0 0 0 5 9 (145477026875659) true = box18909_2_gram187_right := by decide +kernel

private def box18909_2_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram187_left.bind (run row18909Orientation.signs 32 0xa421a24021303210429692a532a5a495a9739253215364a142a1a691a95164a0a480a310a3975397a19561956152a0526052653275a140a1a691a491a971a271a951a03150316390539772a56395a19561957593a95354919051))).map Grid.toRows)
private def box18909_2_gram188_run0 : Option (Grid 12) := box18909_2_gram188_run0Rows.map Grid.ofRows
private theorem box18909_2_gram188_run0_eq : (box18909_2_gram187_left.bind (run row18909Orientation.signs 32 0xa421a24021303210429692a532a5a495a9739253215364a142a1a691a95164a0a480a310a3975397a19561956152a0526052653275a140a1a691a491a971a271a951a03150316390539772a56395a19561957593a95354919051)) = box18909_2_gram188_run0 := by decide +kernel

private def box18909_2_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram188_run0.bind (run row18909Orientation.signs 13 0xa421a24021303210429692a532a5a495a9739253215364a142a1))).map Grid.toRows)
private def box18909_2_gram188_run32 : Option (Grid 12) := box18909_2_gram188_run32Rows.map Grid.ofRows
private theorem box18909_2_gram188_run32_eq : (box18909_2_gram188_run0.bind (run row18909Orientation.signs 13 0xa421a24021303210429692a532a5a495a9739253215364a142a1)) = box18909_2_gram188_run32 := by decide +kernel

private theorem box18909_2_gram188_run : box18909_2_gram187_left.bind (run row18909Orientation.signs 45 0xa421a24021303210429692a532a5a495a9739253215364a142a1a691a95164a0a480a310a3975397a19561956152a0526052653275a140a1a691a491a971a271a951a03150316390539772a56395a19561957593a95354919051) = box18909_2_gram188_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0xa421a24021303210429692a532a5a495a9739253215364a142a1a691a95164a0a480a310a3975397a19561956152a0526052653275a140a1a691a491a971a271a951a03150316390539772a56395a19561957593a95354919051 box18909_2_gram188_run0_eq (box18909_2_gram188_run32_eq)

def box18909_2_gram188 : Tree 12 := .close 45 0xa421a24021303210429692a532a5a495a9739253215364a142a1a691a95164a0a480a310a3975397a19561956152a0526052653275a140a1a691a491a971a271a951a03150316390539772a56395a19561957593a95354919051
private theorem box18909_2_gram188_checked : box18909_2_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram187_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram188_run (by decide +kernel)

private def box18909_2_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram187_right.bind (run row18909Orientation.signs 5 0x10a3a031a397a195a951))).map Grid.toRows)
private def box18909_2_gram189_run0 : Option (Grid 12) := box18909_2_gram189_run0Rows.map Grid.ofRows
private theorem box18909_2_gram189_run0_eq : (box18909_2_gram187_right.bind (run row18909Orientation.signs 5 0x10a3a031a397a195a951)) = box18909_2_gram189_run0 := by decide +kernel

private theorem box18909_2_gram189_run : box18909_2_gram187_right.bind (run row18909Orientation.signs 5 0x10a3a031a397a195a951) = box18909_2_gram189_run0 :=
  box18909_2_gram189_run0_eq

def box18909_2_gram189 : Tree 12 := .close 5 0x10a3a031a397a195a951
private theorem box18909_2_gram189_checked : box18909_2_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram187_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram189_run (by decide +kernel)

def box18909_2_gram187 : Tree 12 := .split 25 0x75a1a480a840a195a973a352a052a271a031a39772a5a29372936152653275a1a4917291a95172516390a195759392539031 5 9 (145477026875659) box18909_2_gram188 box18909_2_gram189
private theorem box18909_2_gram187_checked : box18909_2_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram185_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram187_run box18909_2_gram187_left_eq box18909_2_gram187_right_eq box18909_2_gram188_checked box18909_2_gram189_checked

def box18909_2_gram185 : Tree 12 := .split 23 0xa093a073a352a397a293a971a951a397a195a971a951a321a195a971a4714251a195759174915491a971a9519051 3 9 (-86682027774671) box18909_2_gram186 box18909_2_gram187
private theorem box18909_2_gram185_checked : box18909_2_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram184_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram185_run box18909_2_gram185_left_eq box18909_2_gram185_right_eq box18909_2_gram186_checked box18909_2_gram187_checked

private def box18909_2_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram184_right.bind (run row18909Orientation.signs 32 0xa1959174a2932153a97143515341a321a195749154914391a971a195a971a471a097a195917475917491a971a195917470937491a971a397a1958194719491747491a9719051))).map Grid.toRows)
private def box18909_2_gram190_run0 : Option (Grid 12) := box18909_2_gram190_run0Rows.map Grid.ofRows
private theorem box18909_2_gram190_run0_eq : (box18909_2_gram184_right.bind (run row18909Orientation.signs 32 0xa1959174a2932153a97143515341a321a195749154914391a971a195a971a471a097a195917475917491a971a195917470937491a971a397a1958194719491747491a9719051)) = box18909_2_gram190_run0 := by decide +kernel

private def box18909_2_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram190_run0.bind (run row18909Orientation.signs 3 0xa1959174a293))).map Grid.toRows)
private def box18909_2_gram190_run32 : Option (Grid 12) := box18909_2_gram190_run32Rows.map Grid.ofRows
private theorem box18909_2_gram190_run32_eq : (box18909_2_gram190_run0.bind (run row18909Orientation.signs 3 0xa1959174a293)) = box18909_2_gram190_run32 := by decide +kernel

private theorem box18909_2_gram190_run : box18909_2_gram184_right.bind (run row18909Orientation.signs 35 0xa1959174a2932153a97143515341a321a195749154914391a971a195a971a471a097a195917475917491a971a195917470937491a971a397a1958194719491747491a9719051) = box18909_2_gram190_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0xa1959174a2932153a97143515341a321a195749154914391a971a195a971a471a097a195917475917491a971a195917470937491a971a397a1958194719491747491a9719051 box18909_2_gram190_run0_eq (box18909_2_gram190_run32_eq)

private def box18909_2_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram190_run32 0 0 3 9 (-86682027774671) false).map Grid.toRows)
private def box18909_2_gram190_left : Option (Grid 12) := box18909_2_gram190_leftRows.map Grid.ofRows
private theorem box18909_2_gram190_left_eq : splitChild? row18909Orientation.signs box18909_2_gram190_run32 0 0 3 9 (-86682027774671) false = box18909_2_gram190_left := by decide +kernel

private def box18909_2_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram190_run32 0 0 3 9 (-86682027774671) true).map Grid.toRows)
private def box18909_2_gram190_right : Option (Grid 12) := box18909_2_gram190_rightRows.map Grid.ofRows
private theorem box18909_2_gram190_right_eq : splitChild? row18909Orientation.signs box18909_2_gram190_run32 0 0 3 9 (-86682027774671) true = box18909_2_gram190_right := by decide +kernel

private def box18909_2_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram190_left.bind (run row18909Orientation.signs 28 0x10a3a193a093a9739372a352a05272a1a2719251325172902170a397539772a5a1957593a29370939253a35275a1a9719051953190313210))).map Grid.toRows)
private def box18909_2_gram191_run0 : Option (Grid 12) := box18909_2_gram191_run0Rows.map Grid.ofRows
private theorem box18909_2_gram191_run0_eq : (box18909_2_gram190_left.bind (run row18909Orientation.signs 28 0x10a3a193a093a9739372a352a05272a1a2719251325172902170a397539772a5a1957593a29370939253a35275a1a9719051953190313210)) = box18909_2_gram191_run0 := by decide +kernel

private theorem box18909_2_gram191_run : box18909_2_gram190_left.bind (run row18909Orientation.signs 28 0x10a3a193a093a9739372a352a05272a1a2719251325172902170a397539772a5a1957593a29370939253a35275a1a9719051953190313210) = box18909_2_gram191_run0 :=
  box18909_2_gram191_run0_eq

def box18909_2_gram191 : Tree 12 := .close 28 0x10a3a193a093a9739372a352a05272a1a2719251325172902170a397539772a5a1957593a29370939253a35275a1a9719051953190313210
private theorem box18909_2_gram191_checked : box18909_2_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram190_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram191_run (by decide +kernel)

private def box18909_2_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram190_right.bind (run row18909Orientation.signs 32 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a2712130a31032105397a0712130321072a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271a071a31072a5a195a973a352a05275a1a27172a5a195a2937293a35275a1a971a07172903210a1957593a293b1938193a093709392532153a971903121303210))).map Grid.toRows)
private def box18909_2_gram192_run0 : Option (Grid 12) := box18909_2_gram192_run0Rows.map Grid.ofRows
private theorem box18909_2_gram192_run0_eq : (box18909_2_gram190_right.bind (run row18909Orientation.signs 32 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a2712130a31032105397a0712130321072a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271a071a31072a5a195a973a352a05275a1a27172a5a195a2937293a35275a1a971a07172903210a1957593a293b1938193a093709392532153a971903121303210)) = box18909_2_gram192_run0 := by decide +kernel

private def box18909_2_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram192_run0.bind (run row18909Orientation.signs 32 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a2712130a31032105397a0712130321072a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271))).map Grid.toRows)
private def box18909_2_gram192_run32 : Option (Grid 12) := box18909_2_gram192_run32Rows.map Grid.ofRows
private theorem box18909_2_gram192_run32_eq : (box18909_2_gram192_run0.bind (run row18909Orientation.signs 32 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a2712130a31032105397a0712130321072a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271)) = box18909_2_gram192_run32 := by decide +kernel

private def box18909_2_gram192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram192_run32.bind (run row18909Orientation.signs 32 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a2712130a31032105397a0712130321072a5))).map Grid.toRows)
private def box18909_2_gram192_run64 : Option (Grid 12) := box18909_2_gram192_run64Rows.map Grid.ofRows
private theorem box18909_2_gram192_run64_eq : (box18909_2_gram192_run32.bind (run row18909Orientation.signs 32 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a2712130a31032105397a0712130321072a5)) = box18909_2_gram192_run64 := by decide +kernel

private def box18909_2_gram192_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram192_run64.bind (run row18909Orientation.signs 32 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a9739073))).map Grid.toRows)
private def box18909_2_gram192_run96 : Option (Grid 12) := box18909_2_gram192_run96Rows.map Grid.ofRows
private theorem box18909_2_gram192_run96_eq : (box18909_2_gram192_run64.bind (run row18909Orientation.signs 32 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a9739073)) = box18909_2_gram192_run96 := by decide +kernel

private def box18909_2_gram192_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram192_run96.bind (run row18909Orientation.signs 32 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271))).map Grid.toRows)
private def box18909_2_gram192_run128 : Option (Grid 12) := box18909_2_gram192_run128Rows.map Grid.ofRows
private theorem box18909_2_gram192_run128_eq : (box18909_2_gram192_run96.bind (run row18909Orientation.signs 32 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271)) = box18909_2_gram192_run128 := by decide +kernel

private def box18909_2_gram192_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram192_run128.bind (run row18909Orientation.signs 3 0xb3a8539772a5))).map Grid.toRows)
private def box18909_2_gram192_run160 : Option (Grid 12) := box18909_2_gram192_run160Rows.map Grid.ofRows
private theorem box18909_2_gram192_run160_eq : (box18909_2_gram192_run128.bind (run row18909Orientation.signs 3 0xb3a8539772a5)) = box18909_2_gram192_run160 := by decide +kernel

private theorem box18909_2_gram192_run : box18909_2_gram190_right.bind (run row18909Orientation.signs 163 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a2712130a31032105397a0712130321072a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271a071a31072a5a195a973a352a05275a1a27172a5a195a2937293a35275a1a971a07172903210a1957593a293b1938193a093709392532153a971903121303210) = box18909_2_gram192_run160 :=
  run_from_eq row18909Orientation.signs 32 131 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a2712130a31032105397a0712130321072a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271a071a31072a5a195a973a352a05275a1a27172a5a195a2937293a35275a1a971a07172903210a1957593a293b1938193a093709392532153a971903121303210 box18909_2_gram192_run0_eq (run_from_eq row18909Orientation.signs 32 99 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a2712130a31032105397a0712130321072a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271 box18909_2_gram192_run32_eq (run_from_eq row18909Orientation.signs 32 67 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a2712130a31032105397a0712130321072a5 box18909_2_gram192_run64_eq (run_from_eq row18909Orientation.signs 32 35 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a9739073 box18909_2_gram192_run96_eq (run_from_eq row18909Orientation.signs 32 3 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271 box18909_2_gram192_run128_eq (box18909_2_gram192_run160_eq)))))

private def box18909_2_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram192_run160 0 0 5 9 (145477026875659) false).map Grid.toRows)
private def box18909_2_gram192_left : Option (Grid 12) := box18909_2_gram192_leftRows.map Grid.ofRows
private theorem box18909_2_gram192_left_eq : splitChild? row18909Orientation.signs box18909_2_gram192_run160 0 0 5 9 (145477026875659) false = box18909_2_gram192_left := by decide +kernel

private def box18909_2_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram192_run160 0 0 5 9 (145477026875659) true).map Grid.toRows)
private def box18909_2_gram192_right : Option (Grid 12) := box18909_2_gram192_rightRows.map Grid.ofRows
private theorem box18909_2_gram192_right_eq : splitChild? row18909Orientation.signs box18909_2_gram192_run160 0 0 5 9 (145477026875659) true = box18909_2_gram192_right := by decide +kernel

private def box18909_2_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram192_left.bind (run row18909Orientation.signs 32 0xb084b06260526532b271605150314031b4a06390a480539763956194b0736453b0626152a05260526532b7a175a140a1a491b271a271a071435150316390539772a56395a195b184b7a3b4a37593709354919051))).map Grid.toRows)
private def box18909_2_gram193_run0 : Option (Grid 12) := box18909_2_gram193_run0Rows.map Grid.ofRows
private theorem box18909_2_gram193_run0_eq : (box18909_2_gram192_left.bind (run row18909Orientation.signs 32 0xb084b06260526532b271605150314031b4a06390a480539763956194b0736453b0626152a05260526532b7a175a140a1a491b271a271a071435150316390539772a56395a195b184b7a3b4a37593709354919051)) = box18909_2_gram193_run0 := by decide +kernel

private def box18909_2_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram193_run0.bind (run row18909Orientation.signs 10 0xb084b06260526532b271605150314031b4a06390))).map Grid.toRows)
private def box18909_2_gram193_run32 : Option (Grid 12) := box18909_2_gram193_run32Rows.map Grid.ofRows
private theorem box18909_2_gram193_run32_eq : (box18909_2_gram193_run0.bind (run row18909Orientation.signs 10 0xb084b06260526532b271605150314031b4a06390)) = box18909_2_gram193_run32 := by decide +kernel

private theorem box18909_2_gram193_run : box18909_2_gram192_left.bind (run row18909Orientation.signs 42 0xb084b06260526532b271605150314031b4a06390a480539763956194b0736453b0626152a05260526532b7a175a140a1a491b271a271a071435150316390539772a56395a195b184b7a3b4a37593709354919051) = box18909_2_gram193_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0xb084b06260526532b271605150314031b4a06390a480539763956194b0736453b0626152a05260526532b7a175a140a1a491b271a271a071435150316390539772a56395a195b184b7a3b4a37593709354919051 box18909_2_gram193_run0_eq (box18909_2_gram193_run32_eq)

def box18909_2_gram193 : Tree 12 := .close 42 0xb084b06260526532b271605150314031b4a06390a480539763956194b0736453b0626152a05260526532b7a175a140a1a491b271a271a071435150316390539772a56395a195b184b7a3b4a37593709354919051
private theorem box18909_2_gram193_checked : box18909_2_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram192_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram193_run (by decide +kernel)

private def box18909_2_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram192_right.bind (run row18909Orientation.signs 32 0x72b1b7a1b721217021b772a5a195b184759372937093a97390739253b472b172b7a175a170a1b2714271a951905150312130a3103210a3975397429672a5a195b184b7a3b4a375937293a97392532153a05275a1a491a271a071a9512130a3103210))).map Grid.toRows)
private def box18909_2_gram194_run0 : Option (Grid 12) := box18909_2_gram194_run0Rows.map Grid.ofRows
private theorem box18909_2_gram194_run0_eq : (box18909_2_gram192_right.bind (run row18909Orientation.signs 32 0x72b1b7a1b721217021b772a5a195b184759372937093a97390739253b472b172b7a175a170a1b2714271a951905150312130a3103210a3975397429672a5a195b184b7a3b4a375937293a97392532153a05275a1a491a271a071a9512130a3103210)) = box18909_2_gram194_run0 := by decide +kernel

private def box18909_2_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram194_run0.bind (run row18909Orientation.signs 17 0x72b1b7a1b721217021b772a5a195b184759372937093a97390739253b472b172b7a1))).map Grid.toRows)
private def box18909_2_gram194_run32 : Option (Grid 12) := box18909_2_gram194_run32Rows.map Grid.ofRows
private theorem box18909_2_gram194_run32_eq : (box18909_2_gram194_run0.bind (run row18909Orientation.signs 17 0x72b1b7a1b721217021b772a5a195b184759372937093a97390739253b472b172b7a1)) = box18909_2_gram194_run32 := by decide +kernel

private theorem box18909_2_gram194_run : box18909_2_gram192_right.bind (run row18909Orientation.signs 49 0x72b1b7a1b721217021b772a5a195b184759372937093a97390739253b472b172b7a175a170a1b2714271a951905150312130a3103210a3975397429672a5a195b184b7a3b4a375937293a97392532153a05275a1a491a271a071a9512130a3103210) = box18909_2_gram194_run32 :=
  run_from_eq row18909Orientation.signs 32 17 0x72b1b7a1b721217021b772a5a195b184759372937093a97390739253b472b172b7a175a170a1b2714271a951905150312130a3103210a3975397429672a5a195b184b7a3b4a375937293a97392532153a05275a1a491a271a071a9512130a3103210 box18909_2_gram194_run0_eq (box18909_2_gram194_run32_eq)

def box18909_2_gram194 : Tree 12 := .close 49 0x72b1b7a1b721217021b772a5a195b184759372937093a97390739253b472b172b7a175a170a1b2714271a951905150312130a3103210a3975397429672a5a195b184b7a3b4a375937293a97392532153a05275a1a491a271a071a9512130a3103210
private theorem box18909_2_gram194_checked : box18909_2_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram192_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram194_run (by decide +kernel)

def box18909_2_gram192 : Tree 12 := .split 163 0xb3a8539772a5a195759372937093a973907392532153a05275a170a1a271a071a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a491a271a071a480a8402130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a2712130a31032105397a0712130321072a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271a071a31072a5a195a973a352a05275a1a27172a5a195a2937293a35275a1a971a07172903210a1957593a293b1938193a093709392532153a971903121303210 5 9 (145477026875659) box18909_2_gram193 box18909_2_gram194
private theorem box18909_2_gram192_checked : box18909_2_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram190_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram192_run box18909_2_gram192_left_eq box18909_2_gram192_right_eq box18909_2_gram193_checked box18909_2_gram194_checked

def box18909_2_gram190 : Tree 12 := .split 35 0xa1959174a2932153a97143515341a321a195749154914391a971a195a971a471a097a195917475917491a971a195917470937491a971a397a1958194719491747491a9719051 3 9 (-86682027774671) box18909_2_gram191 box18909_2_gram192
private theorem box18909_2_gram190_checked : box18909_2_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram184_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram190_run box18909_2_gram190_left_eq box18909_2_gram190_right_eq box18909_2_gram191_checked box18909_2_gram192_checked

def box18909_2_gram184 : Tree 12 := .split 4 0x6395a19570939051 1 9 (109390982763004) box18909_2_gram185 box18909_2_gram190
private theorem box18909_2_gram184_checked : box18909_2_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram183_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram184_run box18909_2_gram184_left_eq box18909_2_gram184_right_eq box18909_2_gram185_checked box18909_2_gram190_checked

private def box18909_2_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram183_right.bind (run row18909Orientation.signs 6 0xa195a9514296a1959253a951))).map Grid.toRows)
private def box18909_2_gram195_run0 : Option (Grid 12) := box18909_2_gram195_run0Rows.map Grid.ofRows
private theorem box18909_2_gram195_run0_eq : (box18909_2_gram183_right.bind (run row18909Orientation.signs 6 0xa195a9514296a1959253a951)) = box18909_2_gram195_run0 := by decide +kernel

private theorem box18909_2_gram195_run : box18909_2_gram183_right.bind (run row18909Orientation.signs 6 0xa195a9514296a1959253a951) = box18909_2_gram195_run0 :=
  box18909_2_gram195_run0_eq

private def box18909_2_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram195_run0 0 0 1 9 (109390982763004) false).map Grid.toRows)
private def box18909_2_gram195_left : Option (Grid 12) := box18909_2_gram195_leftRows.map Grid.ofRows
private theorem box18909_2_gram195_left_eq : splitChild? row18909Orientation.signs box18909_2_gram195_run0 0 0 1 9 (109390982763004) false = box18909_2_gram195_left := by decide +kernel

private def box18909_2_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram195_run0 0 0 1 9 (109390982763004) true).map Grid.toRows)
private def box18909_2_gram195_right : Option (Grid 12) := box18909_2_gram195_rightRows.map Grid.ofRows
private theorem box18909_2_gram195_right_eq : splitChild? row18909Orientation.signs box18909_2_gram195_run0 0 0 1 9 (109390982763004) true = box18909_2_gram195_right := by decide +kernel

private def box18909_2_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram195_left.bind (run row18909Orientation.signs 8 0x32a5a293a9713210a397a1952195a951))).map Grid.toRows)
private def box18909_2_gram196_run0 : Option (Grid 12) := box18909_2_gram196_run0Rows.map Grid.ofRows
private theorem box18909_2_gram196_run0_eq : (box18909_2_gram195_left.bind (run row18909Orientation.signs 8 0x32a5a293a9713210a397a1952195a951)) = box18909_2_gram196_run0 := by decide +kernel

private theorem box18909_2_gram196_run : box18909_2_gram195_left.bind (run row18909Orientation.signs 8 0x32a5a293a9713210a397a1952195a951) = box18909_2_gram196_run0 :=
  box18909_2_gram196_run0_eq

def box18909_2_gram196 : Tree 12 := .close 8 0x32a5a293a9713210a397a1952195a951
private theorem box18909_2_gram196_checked : box18909_2_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram195_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram196_run (by decide +kernel)

private def box18909_2_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram195_right.bind (run row18909Orientation.signs 32 0x973272a1729192513251a231932121303210a39732a5a1952194a2939532a971a95121303210a3974296a19521949174925372539532759174914291a971a95121303210a1957194219491744253749154914391a951))).map Grid.toRows)
private def box18909_2_gram197_run0 : Option (Grid 12) := box18909_2_gram197_run0Rows.map Grid.ofRows
private theorem box18909_2_gram197_run0_eq : (box18909_2_gram195_right.bind (run row18909Orientation.signs 32 0x973272a1729192513251a231932121303210a39732a5a1952194a2939532a971a95121303210a3974296a19521949174925372539532759174914291a971a95121303210a1957194219491744253749154914391a951)) = box18909_2_gram197_run0 := by decide +kernel

private def box18909_2_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram197_run0.bind (run row18909Orientation.signs 11 0x973272a1729192513251a231932121303210a39732a5))).map Grid.toRows)
private def box18909_2_gram197_run32 : Option (Grid 12) := box18909_2_gram197_run32Rows.map Grid.ofRows
private theorem box18909_2_gram197_run32_eq : (box18909_2_gram197_run0.bind (run row18909Orientation.signs 11 0x973272a1729192513251a231932121303210a39732a5)) = box18909_2_gram197_run32 := by decide +kernel

private theorem box18909_2_gram197_run : box18909_2_gram195_right.bind (run row18909Orientation.signs 43 0x973272a1729192513251a231932121303210a39732a5a1952194a2939532a971a95121303210a3974296a19521949174925372539532759174914291a971a95121303210a1957194219491744253749154914391a951) = box18909_2_gram197_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x973272a1729192513251a231932121303210a39732a5a1952194a2939532a971a95121303210a3974296a19521949174925372539532759174914291a971a95121303210a1957194219491744253749154914391a951 box18909_2_gram197_run0_eq (box18909_2_gram197_run32_eq)

def box18909_2_gram197 : Tree 12 := .close 43 0x973272a1729192513251a231932121303210a39732a5a1952194a2939532a971a95121303210a3974296a19521949174925372539532759174914291a971a95121303210a1957194219491744253749154914391a951
private theorem box18909_2_gram197_checked : box18909_2_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram195_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram197_run (by decide +kernel)

def box18909_2_gram195 : Tree 12 := .split 6 0xa195a9514296a1959253a951 1 9 (109390982763004) box18909_2_gram196 box18909_2_gram197
private theorem box18909_2_gram195_checked : box18909_2_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram183_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram195_run box18909_2_gram195_left_eq box18909_2_gram195_right_eq box18909_2_gram196_checked box18909_2_gram197_checked

def box18909_2_gram183 : Tree 12 := .split 3 0x659392539532 5 9 (163560169299923) box18909_2_gram184 box18909_2_gram195
theorem box18909_2_gram183_checked : box18909_2_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram182_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram183_run box18909_2_gram183_left_eq box18909_2_gram183_right_eq box18909_2_gram184_checked box18909_2_gram195_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
