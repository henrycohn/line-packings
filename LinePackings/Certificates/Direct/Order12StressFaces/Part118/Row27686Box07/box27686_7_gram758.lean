module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram757_left.bind (run row27686Orientation.signs 11 0x21732130321021732130321021733210217332102130))).map Grid.toRows)
private def box27686_7_gram758_run0 : Option (Grid 12) := box27686_7_gram758_run0Rows.map Grid.ofRows
private theorem box27686_7_gram758_run0_eq : (box27686_7_gram757_left.bind (run row27686Orientation.signs 11 0x21732130321021732130321021733210217332102130)) = box27686_7_gram758_run0 := by decide +kernel

private theorem box27686_7_gram758_run : box27686_7_gram757_left.bind (run row27686Orientation.signs 11 0x21732130321021732130321021733210217332102130) = box27686_7_gram758_run0 :=
  box27686_7_gram758_run0_eq

private def box27686_7_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram758_run0 0 0 1 7 (-40853768433246) false).map Grid.toRows)
private def box27686_7_gram758_left : Option (Grid 12) := box27686_7_gram758_leftRows.map Grid.ofRows
private theorem box27686_7_gram758_left_eq : splitChild? row27686Orientation.signs box27686_7_gram758_run0 0 0 1 7 (-40853768433246) false = box27686_7_gram758_left := by decide +kernel

private def box27686_7_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram758_run0 0 0 1 7 (-40853768433246) true).map Grid.toRows)
private def box27686_7_gram758_right : Option (Grid 12) := box27686_7_gram758_rightRows.map Grid.ofRows
private theorem box27686_7_gram758_right_eq : splitChild? row27686Orientation.signs box27686_7_gram758_run0 0 0 1 7 (-40853768433246) true = box27686_7_gram758_right := by decide +kernel

private def box27686_7_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram758_left.bind (run row27686Orientation.signs 5 0x637295413210547175a1))).map Grid.toRows)
private def box27686_7_gram759_run0 : Option (Grid 12) := box27686_7_gram759_run0Rows.map Grid.ofRows
private theorem box27686_7_gram759_run0_eq : (box27686_7_gram758_left.bind (run row27686Orientation.signs 5 0x637295413210547175a1)) = box27686_7_gram759_run0 := by decide +kernel

private theorem box27686_7_gram759_run : box27686_7_gram758_left.bind (run row27686Orientation.signs 5 0x637295413210547175a1) = box27686_7_gram759_run0 :=
  box27686_7_gram759_run0_eq

private def box27686_7_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram759_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram759_left : Option (Grid 12) := box27686_7_gram759_leftRows.map Grid.ofRows
private theorem box27686_7_gram759_left_eq : splitChild? row27686Orientation.signs box27686_7_gram759_run0 0 0 1 10 (134803401766387) false = box27686_7_gram759_left := by decide +kernel

private def box27686_7_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram759_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram759_right : Option (Grid 12) := box27686_7_gram759_rightRows.map Grid.ofRows
private theorem box27686_7_gram759_right_eq : splitChild? row27686Orientation.signs box27686_7_gram759_run0 0 0 1 10 (134803401766387) true = box27686_7_gram759_right := by decide +kernel

private def box27686_7_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram759_left.bind (run row27686Orientation.signs 6 0x7653635261524375527375a1))).map Grid.toRows)
private def box27686_7_gram760_run0 : Option (Grid 12) := box27686_7_gram760_run0Rows.map Grid.ofRows
private theorem box27686_7_gram760_run0_eq : (box27686_7_gram759_left.bind (run row27686Orientation.signs 6 0x7653635261524375527375a1)) = box27686_7_gram760_run0 := by decide +kernel

private theorem box27686_7_gram760_run : box27686_7_gram759_left.bind (run row27686Orientation.signs 6 0x7653635261524375527375a1) = box27686_7_gram760_run0 :=
  box27686_7_gram760_run0_eq

private def box27686_7_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram760_run0 0 0 3 7 (24322323144044) false).map Grid.toRows)
private def box27686_7_gram760_left : Option (Grid 12) := box27686_7_gram760_leftRows.map Grid.ofRows
private theorem box27686_7_gram760_left_eq : splitChild? row27686Orientation.signs box27686_7_gram760_run0 0 0 3 7 (24322323144044) false = box27686_7_gram760_left := by decide +kernel

private def box27686_7_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram760_run0 0 0 3 7 (24322323144044) true).map Grid.toRows)
private def box27686_7_gram760_right : Option (Grid 12) := box27686_7_gram760_rightRows.map Grid.ofRows
private theorem box27686_7_gram760_right_eq : splitChild? row27686Orientation.signs box27686_7_gram760_run0 0 0 3 7 (24322323144044) true = box27686_7_gram760_right := by decide +kernel

private def box27686_7_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram760_left.bind (run row27686Orientation.signs 15 0x61a5a621213061a5a273a621321061a5a6212130321087a3a2732173a371))).map Grid.toRows)
private def box27686_7_gram761_run0 : Option (Grid 12) := box27686_7_gram761_run0Rows.map Grid.ofRows
private theorem box27686_7_gram761_run0_eq : (box27686_7_gram760_left.bind (run row27686Orientation.signs 15 0x61a5a621213061a5a273a621321061a5a6212130321087a3a2732173a371)) = box27686_7_gram761_run0 := by decide +kernel

private theorem box27686_7_gram761_run : box27686_7_gram760_left.bind (run row27686Orientation.signs 15 0x61a5a621213061a5a273a621321061a5a6212130321087a3a2732173a371) = box27686_7_gram761_run0 :=
  box27686_7_gram761_run0_eq

private def box27686_7_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram761_run0 0 0 1 7 (-52597472599889) false).map Grid.toRows)
private def box27686_7_gram761_left : Option (Grid 12) := box27686_7_gram761_leftRows.map Grid.ofRows
private theorem box27686_7_gram761_left_eq : splitChild? row27686Orientation.signs box27686_7_gram761_run0 0 0 1 7 (-52597472599889) false = box27686_7_gram761_left := by decide +kernel

private def box27686_7_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram761_run0 0 0 1 7 (-52597472599889) true).map Grid.toRows)
private def box27686_7_gram761_right : Option (Grid 12) := box27686_7_gram761_rightRows.map Grid.ofRows
private theorem box27686_7_gram761_right_eq : splitChild? row27686Orientation.signs box27686_7_gram761_run0 0 0 1 7 (-52597472599889) true = box27686_7_gram761_right := by decide +kernel

private def box27686_7_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram761_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b686a58573987196718571537197419731a62187a3a273914387a175a1a371637143717621))).map Grid.toRows)
private def box27686_7_gram762_run0 : Option (Grid 12) := box27686_7_gram762_run0Rows.map Grid.ofRows
private theorem box27686_7_gram762_run0_eq : (box27686_7_gram761_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b686a58573987196718571537197419731a62187a3a273914387a175a1a371637143717621)) = box27686_7_gram762_run0 := by decide +kernel

private theorem box27686_7_gram762_run : box27686_7_gram761_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b686a58573987196718571537197419731a62187a3a273914387a175a1a371637143717621) = box27686_7_gram762_run0 :=
  box27686_7_gram762_run0_eq

def box27686_7_gram762 : Tree 12 := .close 22 0x63b996b8b39898b686a58573987196718571537197419731a62187a3a273914387a175a1a371637143717621
private theorem box27686_7_gram762_checked : box27686_7_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram761_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram762_run (by decide +kernel)

private def box27686_7_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram761_right.bind (run row27686Orientation.signs 27 0x63b8b39898b6637575a3a382987196718671826197419731762121303210617587a375a3a2738273217391438671a371537143717621))).map Grid.toRows)
private def box27686_7_gram763_run0 : Option (Grid 12) := box27686_7_gram763_run0Rows.map Grid.ofRows
private theorem box27686_7_gram763_run0_eq : (box27686_7_gram761_right.bind (run row27686Orientation.signs 27 0x63b8b39898b6637575a3a382987196718671826197419731762121303210617587a375a3a2738273217391438671a371537143717621)) = box27686_7_gram763_run0 := by decide +kernel

private theorem box27686_7_gram763_run : box27686_7_gram761_right.bind (run row27686Orientation.signs 27 0x63b8b39898b6637575a3a382987196718671826197419731762121303210617587a375a3a2738273217391438671a371537143717621) = box27686_7_gram763_run0 :=
  box27686_7_gram763_run0_eq

def box27686_7_gram763 : Tree 12 := .close 27 0x63b8b39898b6637575a3a382987196718671826197419731762121303210617587a375a3a2738273217391438671a371537143717621
private theorem box27686_7_gram763_checked : box27686_7_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram761_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram763_run (by decide +kernel)

def box27686_7_gram761 : Tree 12 := .split 15 0x61a5a621213061a5a273a621321061a5a6212130321087a3a2732173a371 1 7 (-52597472599889) box27686_7_gram762 box27686_7_gram763
private theorem box27686_7_gram761_checked : box27686_7_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram760_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram761_run box27686_7_gram761_left_eq box27686_7_gram761_right_eq box27686_7_gram762_checked box27686_7_gram763_checked

private def box27686_7_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram760_right.bind (run row27686Orientation.signs 16 0x61a5a62161a5a6212130321061a5a2732173a62121303210a27321732130a371))).map Grid.toRows)
private def box27686_7_gram764_run0 : Option (Grid 12) := box27686_7_gram764_run0Rows.map Grid.ofRows
private theorem box27686_7_gram764_run0_eq : (box27686_7_gram760_right.bind (run row27686Orientation.signs 16 0x61a5a62161a5a6212130321061a5a2732173a62121303210a27321732130a371)) = box27686_7_gram764_run0 := by decide +kernel

private theorem box27686_7_gram764_run : box27686_7_gram760_right.bind (run row27686Orientation.signs 16 0x61a5a62161a5a6212130321061a5a2732173a62121303210a27321732130a371) = box27686_7_gram764_run0 :=
  box27686_7_gram764_run0_eq

private def box27686_7_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram764_run0 0 0 1 7 (-52597472599889) false).map Grid.toRows)
private def box27686_7_gram764_left : Option (Grid 12) := box27686_7_gram764_leftRows.map Grid.ofRows
private theorem box27686_7_gram764_left_eq : splitChild? row27686Orientation.signs box27686_7_gram764_run0 0 0 1 7 (-52597472599889) false = box27686_7_gram764_left := by decide +kernel

private def box27686_7_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram764_run0 0 0 1 7 (-52597472599889) true).map Grid.toRows)
private def box27686_7_gram764_right : Option (Grid 12) := box27686_7_gram764_rightRows.map Grid.ofRows
private theorem box27686_7_gram764_right_eq : splitChild? row27686Orientation.signs box27686_7_gram764_run0 0 0 1 7 (-52597472599889) true = box27686_7_gram764_right := by decide +kernel

private def box27686_7_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram764_left.bind (run row27686Orientation.signs 16 0x826186b996b898b6827381739871967186719741973187a39143a37143717621))).map Grid.toRows)
private def box27686_7_gram765_run0 : Option (Grid 12) := box27686_7_gram765_run0Rows.map Grid.ofRows
private theorem box27686_7_gram765_run0_eq : (box27686_7_gram764_left.bind (run row27686Orientation.signs 16 0x826186b996b898b6827381739871967186719741973187a39143a37143717621)) = box27686_7_gram765_run0 := by decide +kernel

private theorem box27686_7_gram765_run : box27686_7_gram764_left.bind (run row27686Orientation.signs 16 0x826186b996b898b6827381739871967186719741973187a39143a37143717621) = box27686_7_gram765_run0 :=
  box27686_7_gram765_run0_eq

def box27686_7_gram765 : Tree 12 := .close 16 0x826186b996b898b6827381739871967186719741973187a39143a37143717621
private theorem box27686_7_gram765_checked : box27686_7_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram764_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram765_run (by decide +kernel)

private def box27686_7_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram764_right.bind (run row27686Orientation.signs 20 0x63b996b8b39898b698719671867163719731762121303210617587a32173914375a1a37143717621))).map Grid.toRows)
private def box27686_7_gram766_run0 : Option (Grid 12) := box27686_7_gram766_run0Rows.map Grid.ofRows
private theorem box27686_7_gram766_run0_eq : (box27686_7_gram764_right.bind (run row27686Orientation.signs 20 0x63b996b8b39898b698719671867163719731762121303210617587a32173914375a1a37143717621)) = box27686_7_gram766_run0 := by decide +kernel

private theorem box27686_7_gram766_run : box27686_7_gram764_right.bind (run row27686Orientation.signs 20 0x63b996b8b39898b698719671867163719731762121303210617587a32173914375a1a37143717621) = box27686_7_gram766_run0 :=
  box27686_7_gram766_run0_eq

def box27686_7_gram766 : Tree 12 := .close 20 0x63b996b8b39898b698719671867163719731762121303210617587a32173914375a1a37143717621
private theorem box27686_7_gram766_checked : box27686_7_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram764_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram766_run (by decide +kernel)

def box27686_7_gram764 : Tree 12 := .split 16 0x61a5a62161a5a6212130321061a5a2732173a62121303210a27321732130a371 1 7 (-52597472599889) box27686_7_gram765 box27686_7_gram766
private theorem box27686_7_gram764_checked : box27686_7_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram760_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram764_run box27686_7_gram764_left_eq box27686_7_gram764_right_eq box27686_7_gram765_checked box27686_7_gram766_checked

def box27686_7_gram760 : Tree 12 := .split 6 0x7653635261524375527375a1 3 7 (24322323144044) box27686_7_gram761 box27686_7_gram764
private theorem box27686_7_gram760_checked : box27686_7_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram759_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram760_run box27686_7_gram760_left_eq box27686_7_gram760_right_eq box27686_7_gram761_checked box27686_7_gram764_checked

private def box27686_7_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram759_right.bind (run row27686Orientation.signs 7 0xa9537653537143a787a1a471a371))).map Grid.toRows)
private def box27686_7_gram767_run0 : Option (Grid 12) := box27686_7_gram767_run0Rows.map Grid.ofRows
private theorem box27686_7_gram767_run0_eq : (box27686_7_gram759_right.bind (run row27686Orientation.signs 7 0xa9537653537143a787a1a471a371)) = box27686_7_gram767_run0 := by decide +kernel

private theorem box27686_7_gram767_run : box27686_7_gram759_right.bind (run row27686Orientation.signs 7 0xa9537653537143a787a1a471a371) = box27686_7_gram767_run0 :=
  box27686_7_gram767_run0_eq

private def box27686_7_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram767_run0 0 0 3 7 (24322323144044) false).map Grid.toRows)
private def box27686_7_gram767_left : Option (Grid 12) := box27686_7_gram767_leftRows.map Grid.ofRows
private theorem box27686_7_gram767_left_eq : splitChild? row27686Orientation.signs box27686_7_gram767_run0 0 0 3 7 (24322323144044) false = box27686_7_gram767_left := by decide +kernel

private def box27686_7_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram767_run0 0 0 3 7 (24322323144044) true).map Grid.toRows)
private def box27686_7_gram767_right : Option (Grid 12) := box27686_7_gram767_rightRows.map Grid.ofRows
private theorem box27686_7_gram767_right_eq : splitChild? row27686Orientation.signs box27686_7_gram767_run0 0 0 3 7 (24322323144044) true = box27686_7_gram767_right := by decide +kernel

private def box27686_7_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram767_left.bind (run row27686Orientation.signs 32 0x98b661a587a375a38573a27382739143a382873282614031a621862161a587a3a27382735073a3828261a6212130321043a761a587a375a3a27382732173a382a6219610321061a5a2738273217382616451a62160212130321061a5a62186212130321061a5a273827321735031a6212130321061a5a273217391437032547153712130321043a787a375a32173a37153714371))).map Grid.toRows)
private def box27686_7_gram768_run0 : Option (Grid 12) := box27686_7_gram768_run0Rows.map Grid.ofRows
private theorem box27686_7_gram768_run0_eq : (box27686_7_gram767_left.bind (run row27686Orientation.signs 32 0x98b661a587a375a38573a27382739143a382873282614031a621862161a587a3a27382735073a3828261a6212130321043a761a587a375a3a27382732173a382a6219610321061a5a2738273217382616451a62160212130321061a5a62186212130321061a5a273827321735031a6212130321061a5a273217391437032547153712130321043a787a375a32173a37153714371)) = box27686_7_gram768_run0 := by decide +kernel

private def box27686_7_gram768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram768_run0.bind (run row27686Orientation.signs 32 0x98b661a587a375a38573a27382739143a382873282614031a621862161a587a3a27382735073a3828261a6212130321043a761a587a375a3a27382732173a382a6219610321061a5a2738273217382616451a621))).map Grid.toRows)
private def box27686_7_gram768_run32 : Option (Grid 12) := box27686_7_gram768_run32Rows.map Grid.ofRows
private theorem box27686_7_gram768_run32_eq : (box27686_7_gram768_run0.bind (run row27686Orientation.signs 32 0x98b661a587a375a38573a27382739143a382873282614031a621862161a587a3a27382735073a3828261a6212130321043a761a587a375a3a27382732173a382a6219610321061a5a2738273217382616451a621)) = box27686_7_gram768_run32 := by decide +kernel

private def box27686_7_gram768_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram768_run32.bind (run row27686Orientation.signs 10 0x98b661a587a375a38573a27382739143a3828732))).map Grid.toRows)
private def box27686_7_gram768_run64 : Option (Grid 12) := box27686_7_gram768_run64Rows.map Grid.ofRows
private theorem box27686_7_gram768_run64_eq : (box27686_7_gram768_run32.bind (run row27686Orientation.signs 10 0x98b661a587a375a38573a27382739143a3828732)) = box27686_7_gram768_run64 := by decide +kernel

private theorem box27686_7_gram768_run : box27686_7_gram767_left.bind (run row27686Orientation.signs 74 0x98b661a587a375a38573a27382739143a382873282614031a621862161a587a3a27382735073a3828261a6212130321043a761a587a375a3a27382732173a382a6219610321061a5a2738273217382616451a62160212130321061a5a62186212130321061a5a273827321735031a6212130321061a5a273217391437032547153712130321043a787a375a32173a37153714371) = box27686_7_gram768_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x98b661a587a375a38573a27382739143a382873282614031a621862161a587a3a27382735073a3828261a6212130321043a761a587a375a3a27382732173a382a6219610321061a5a2738273217382616451a62160212130321061a5a62186212130321061a5a273827321735031a6212130321061a5a273217391437032547153712130321043a787a375a32173a37153714371 box27686_7_gram768_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x98b661a587a375a38573a27382739143a382873282614031a621862161a587a3a27382735073a3828261a6212130321043a761a587a375a3a27382732173a382a6219610321061a5a2738273217382616451a621 box27686_7_gram768_run32_eq (box27686_7_gram768_run64_eq))

private def box27686_7_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram768_run64 0 0 1 7 (-52597472599889) false).map Grid.toRows)
private def box27686_7_gram768_left : Option (Grid 12) := box27686_7_gram768_leftRows.map Grid.ofRows
private theorem box27686_7_gram768_left_eq : splitChild? row27686Orientation.signs box27686_7_gram768_run64 0 0 1 7 (-52597472599889) false = box27686_7_gram768_left := by decide +kernel

private def box27686_7_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram768_run64 0 0 1 7 (-52597472599889) true).map Grid.toRows)
private def box27686_7_gram768_right : Option (Grid 12) := box27686_7_gram768_rightRows.map Grid.ofRows
private theorem box27686_7_gram768_right_eq : splitChild? row27686Orientation.signs box27686_7_gram768_run64 0 0 1 7 (-52597472599889) true = box27686_7_gram768_right := by decide +kernel

private def box27686_7_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram768_left.bind (run row27686Orientation.signs 32 0x60949064605490a36493a073a3826471547163718261a0517051503140317621a940961086b998b661a5639475a3a983a273827350739853954391439671a47164715471a37153714371a051705197419731a621862176219140))).map Grid.toRows)
private def box27686_7_gram769_run0 : Option (Grid 12) := box27686_7_gram769_run0Rows.map Grid.ofRows
private theorem box27686_7_gram769_run0_eq : (box27686_7_gram768_left.bind (run row27686Orientation.signs 32 0x60949064605490a36493a073a3826471547163718261a0517051503140317621a940961086b998b661a5639475a3a983a273827350739853954391439671a47164715471a37153714371a051705197419731a621862176219140)) = box27686_7_gram769_run0 := by decide +kernel

private def box27686_7_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram769_run0.bind (run row27686Orientation.signs 13 0x60949064605490a36493a073a3826471547163718261a0517051))).map Grid.toRows)
private def box27686_7_gram769_run32 : Option (Grid 12) := box27686_7_gram769_run32Rows.map Grid.ofRows
private theorem box27686_7_gram769_run32_eq : (box27686_7_gram769_run0.bind (run row27686Orientation.signs 13 0x60949064605490a36493a073a3826471547163718261a0517051)) = box27686_7_gram769_run32 := by decide +kernel

private theorem box27686_7_gram769_run : box27686_7_gram768_left.bind (run row27686Orientation.signs 45 0x60949064605490a36493a073a3826471547163718261a0517051503140317621a940961086b998b661a5639475a3a983a273827350739853954391439671a47164715471a37153714371a051705197419731a621862176219140) = box27686_7_gram769_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x60949064605490a36493a073a3826471547163718261a0517051503140317621a940961086b998b661a5639475a3a983a273827350739853954391439671a47164715471a37153714371a051705197419731a621862176219140 box27686_7_gram769_run0_eq (box27686_7_gram769_run32_eq)

def box27686_7_gram769 : Tree 12 := .close 45 0x60949064605490a36493a073a3826471547163718261a0517051503140317621a940961086b998b661a5639475a3a983a273827350739853954391439671a47164715471a37153714371a051705197419731a621862176219140
private theorem box27686_7_gram769_checked : box27686_7_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram768_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram769_run (by decide +kernel)

private def box27686_7_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram768_right.bind (run row27686Orientation.signs 22 0x76546493964376326471547163b9b39843a798b66375617575a396718671a471a37153714371973176219140))).map Grid.toRows)
private def box27686_7_gram770_run0 : Option (Grid 12) := box27686_7_gram770_run0Rows.map Grid.ofRows
private theorem box27686_7_gram770_run0_eq : (box27686_7_gram768_right.bind (run row27686Orientation.signs 22 0x76546493964376326471547163b9b39843a798b66375617575a396718671a471a37153714371973176219140)) = box27686_7_gram770_run0 := by decide +kernel

private theorem box27686_7_gram770_run : box27686_7_gram768_right.bind (run row27686Orientation.signs 22 0x76546493964376326471547163b9b39843a798b66375617575a396718671a471a37153714371973176219140) = box27686_7_gram770_run0 :=
  box27686_7_gram770_run0_eq

def box27686_7_gram770 : Tree 12 := .close 22 0x76546493964376326471547163b9b39843a798b66375617575a396718671a471a37153714371973176219140
private theorem box27686_7_gram770_checked : box27686_7_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram768_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram770_run (by decide +kernel)

def box27686_7_gram768 : Tree 12 := .split 74 0x98b661a587a375a38573a27382739143a382873282614031a621862161a587a3a27382735073a3828261a6212130321043a761a587a375a3a27382732173a382a6219610321061a5a2738273217382616451a62160212130321061a5a62186212130321061a5a273827321735031a6212130321061a5a273217391437032547153712130321043a787a375a32173a37153714371 1 7 (-52597472599889) box27686_7_gram769 box27686_7_gram770
private theorem box27686_7_gram768_checked : box27686_7_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram767_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram768_run box27686_7_gram768_left_eq box27686_7_gram768_right_eq box27686_7_gram769_checked box27686_7_gram770_checked

private def box27686_7_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram767_right.bind (run row27686Orientation.signs 32 0x8261862161a5a621321061a5a2738273a6212130321061a52173a6212130321061a5a273217321303210217391402130321075a340312130321043a787a32173a3714371))).map Grid.toRows)
private def box27686_7_gram771_run0 : Option (Grid 12) := box27686_7_gram771_run0Rows.map Grid.ofRows
private theorem box27686_7_gram771_run0_eq : (box27686_7_gram767_right.bind (run row27686Orientation.signs 32 0x8261862161a5a621321061a5a2738273a6212130321061a52173a6212130321061a5a273217321303210217391402130321075a340312130321043a787a32173a3714371)) = box27686_7_gram771_run0 := by decide +kernel

private def box27686_7_gram771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram771_run0.bind (run row27686Orientation.signs 2 0x82618621))).map Grid.toRows)
private def box27686_7_gram771_run32 : Option (Grid 12) := box27686_7_gram771_run32Rows.map Grid.ofRows
private theorem box27686_7_gram771_run32_eq : (box27686_7_gram771_run0.bind (run row27686Orientation.signs 2 0x82618621)) = box27686_7_gram771_run32 := by decide +kernel

private theorem box27686_7_gram771_run : box27686_7_gram767_right.bind (run row27686Orientation.signs 34 0x8261862161a5a621321061a5a2738273a6212130321061a52173a6212130321061a5a273217321303210217391402130321075a340312130321043a787a32173a3714371) = box27686_7_gram771_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8261862161a5a621321061a5a2738273a6212130321061a52173a6212130321061a5a273217321303210217391402130321075a340312130321043a787a32173a3714371 box27686_7_gram771_run0_eq (box27686_7_gram771_run32_eq)

private def box27686_7_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram771_run32 0 0 1 7 (-52597472599889) false).map Grid.toRows)
private def box27686_7_gram771_left : Option (Grid 12) := box27686_7_gram771_leftRows.map Grid.ofRows
private theorem box27686_7_gram771_left_eq : splitChild? row27686Orientation.signs box27686_7_gram771_run32 0 0 1 7 (-52597472599889) false = box27686_7_gram771_left := by decide +kernel

private def box27686_7_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram771_run32 0 0 1 7 (-52597472599889) true).map Grid.toRows)
private def box27686_7_gram771_right : Option (Grid 12) := box27686_7_gram771_rightRows.map Grid.ofRows
private theorem box27686_7_gram771_right_eq : splitChild? row27686Orientation.signs box27686_7_gram771_run32 0 0 1 7 (-52597472599889) true = box27686_7_gram771_right := by decide +kernel

private def box27686_7_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram771_left.bind (run row27686Orientation.signs 32 0xa5737563a3825362763263718261321086b963b9b39898b661a575a3a27398539543a38296715371826197419731a62186217621914086b998b661a575a390a38573827352732173a0739853954391439671547153717051a3415041973150314031a62186217621a940321043a787a375a38573a2732173a0739143a07275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_7_gram772_run0 : Option (Grid 12) := box27686_7_gram772_run0Rows.map Grid.ofRows
private theorem box27686_7_gram772_run0_eq : (box27686_7_gram771_left.bind (run row27686Orientation.signs 32 0xa5737563a3825362763263718261321086b963b9b39898b661a575a3a27398539543a38296715371826197419731a62186217621914086b998b661a575a390a38573827352732173a0739853954391439671547153717051a3415041973150314031a62186217621a940321043a787a375a38573a2732173a0739143a07275a1a4715471a371537143717031)) = box27686_7_gram772_run0 := by decide +kernel

private def box27686_7_gram772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram772_run0.bind (run row27686Orientation.signs 32 0xa5737563a3825362763263718261321086b963b9b39898b661a575a3a27398539543a38296715371826197419731a62186217621914086b998b661a575a390a38573827352732173a0739853))).map Grid.toRows)
private def box27686_7_gram772_run32 : Option (Grid 12) := box27686_7_gram772_run32Rows.map Grid.ofRows
private theorem box27686_7_gram772_run32_eq : (box27686_7_gram772_run0.bind (run row27686Orientation.signs 32 0xa5737563a3825362763263718261321086b963b9b39898b661a575a3a27398539543a38296715371826197419731a62186217621914086b998b661a575a390a38573827352732173a0739853)) = box27686_7_gram772_run32 := by decide +kernel

private def box27686_7_gram772_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram772_run32.bind (run row27686Orientation.signs 6 0xa5737563a382536276326371))).map Grid.toRows)
private def box27686_7_gram772_run64 : Option (Grid 12) := box27686_7_gram772_run64Rows.map Grid.ofRows
private theorem box27686_7_gram772_run64_eq : (box27686_7_gram772_run32.bind (run row27686Orientation.signs 6 0xa5737563a382536276326371)) = box27686_7_gram772_run64 := by decide +kernel

private theorem box27686_7_gram772_run : box27686_7_gram771_left.bind (run row27686Orientation.signs 70 0xa5737563a3825362763263718261321086b963b9b39898b661a575a3a27398539543a38296715371826197419731a62186217621914086b998b661a575a390a38573827352732173a0739853954391439671547153717051a3415041973150314031a62186217621a940321043a787a375a38573a2732173a0739143a07275a1a4715471a371537143717031) = box27686_7_gram772_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xa5737563a3825362763263718261321086b963b9b39898b661a575a3a27398539543a38296715371826197419731a62186217621914086b998b661a575a390a38573827352732173a0739853954391439671547153717051a3415041973150314031a62186217621a940321043a787a375a38573a2732173a0739143a07275a1a4715471a371537143717031 box27686_7_gram772_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xa5737563a3825362763263718261321086b963b9b39898b661a575a3a27398539543a38296715371826197419731a62186217621914086b998b661a575a390a38573827352732173a0739853 box27686_7_gram772_run32_eq (box27686_7_gram772_run64_eq))

def box27686_7_gram772 : Tree 12 := .close 70 0xa5737563a3825362763263718261321086b963b9b39898b661a575a3a27398539543a38296715371826197419731a62186217621914086b998b661a575a390a38573827352732173a0739853954391439671547153717051a3415041973150314031a62186217621a940321043a787a375a38573a2732173a0739143a07275a1a4715471a371537143717031
private theorem box27686_7_gram772_checked : box27686_7_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram771_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram772_run (by decide +kernel)

private def box27686_7_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram771_right.bind (run row27686Orientation.signs 26 0x10323261321063b9b39898b663756175985395439671867185719731762121303210617587a375a321739143a371537143717621))).map Grid.toRows)
private def box27686_7_gram773_run0 : Option (Grid 12) := box27686_7_gram773_run0Rows.map Grid.ofRows
private theorem box27686_7_gram773_run0_eq : (box27686_7_gram771_right.bind (run row27686Orientation.signs 26 0x10323261321063b9b39898b663756175985395439671867185719731762121303210617587a375a321739143a371537143717621)) = box27686_7_gram773_run0 := by decide +kernel

private theorem box27686_7_gram773_run : box27686_7_gram771_right.bind (run row27686Orientation.signs 26 0x10323261321063b9b39898b663756175985395439671867185719731762121303210617587a375a321739143a371537143717621) = box27686_7_gram773_run0 :=
  box27686_7_gram773_run0_eq

def box27686_7_gram773 : Tree 12 := .close 26 0x10323261321063b9b39898b663756175985395439671867185719731762121303210617587a375a321739143a371537143717621
private theorem box27686_7_gram773_checked : box27686_7_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram771_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram773_run (by decide +kernel)

def box27686_7_gram771 : Tree 12 := .split 34 0x8261862161a5a621321061a5a2738273a6212130321061a52173a6212130321061a5a273217321303210217391402130321075a340312130321043a787a32173a3714371 1 7 (-52597472599889) box27686_7_gram772 box27686_7_gram773
private theorem box27686_7_gram771_checked : box27686_7_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram767_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram771_run box27686_7_gram771_left_eq box27686_7_gram771_right_eq box27686_7_gram772_checked box27686_7_gram773_checked

def box27686_7_gram767 : Tree 12 := .split 7 0xa9537653537143a787a1a471a371 3 7 (24322323144044) box27686_7_gram768 box27686_7_gram771
private theorem box27686_7_gram767_checked : box27686_7_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram759_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram767_run box27686_7_gram767_left_eq box27686_7_gram767_right_eq box27686_7_gram768_checked box27686_7_gram771_checked

def box27686_7_gram759 : Tree 12 := .split 5 0x637295413210547175a1 1 10 (134803401766387) box27686_7_gram760 box27686_7_gram767
private theorem box27686_7_gram759_checked : box27686_7_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram758_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram759_run box27686_7_gram759_left_eq box27686_7_gram759_right_eq box27686_7_gram760_checked box27686_7_gram767_checked

private def box27686_7_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram758_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398539543a38296718671857154715371437182718261617587a375a3a273975395439143a382713282718261862176217321213032106175957487a375a3a273827321735471a3715371437197317621732191402130321061a587a375a3217376536352713253714031a621732121306320321043a775a3a273527321736072703287a175a1a471a3713271703121303210))).map Grid.toRows)
private def box27686_7_gram774_run0 : Option (Grid 12) := box27686_7_gram774_run0Rows.map Grid.ofRows
private theorem box27686_7_gram774_run0_eq : (box27686_7_gram758_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398539543a38296718671857154715371437182718261617587a375a3a273975395439143a382713282718261862176217321213032106175957487a375a3a273827321735471a3715371437197317621732191402130321061a587a375a3217376536352713253714031a621732121306320321043a775a3a273527321736072703287a175a1a471a3713271703121303210)) = box27686_7_gram774_run0 := by decide +kernel

private def box27686_7_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram774_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398539543a38296718671857154715371437182718261617587a375a3a273975395439143a382713282718261862176217321213032106175957487a375a3a273827321735471a37153714371973176217321))).map Grid.toRows)
private def box27686_7_gram774_run32 : Option (Grid 12) := box27686_7_gram774_run32Rows.map Grid.ofRows
private theorem box27686_7_gram774_run32_eq : (box27686_7_gram774_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398539543a38296718671857154715371437182718261617587a375a3a273975395439143a382713282718261862176217321213032106175957487a375a3a273827321735471a37153714371973176217321)) = box27686_7_gram774_run32 := by decide +kernel

private def box27686_7_gram774_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram774_run32.bind (run row27686Orientation.signs 14 0x63b8b39898b6637575a398539543a382967186718571547153714371))).map Grid.toRows)
private def box27686_7_gram774_run64 : Option (Grid 12) := box27686_7_gram774_run64Rows.map Grid.ofRows
private theorem box27686_7_gram774_run64_eq : (box27686_7_gram774_run32.bind (run row27686Orientation.signs 14 0x63b8b39898b6637575a398539543a382967186718571547153714371)) = box27686_7_gram774_run64 := by decide +kernel

private theorem box27686_7_gram774_run : box27686_7_gram758_right.bind (run row27686Orientation.signs 78 0x63b8b39898b6637575a398539543a38296718671857154715371437182718261617587a375a3a273975395439143a382713282718261862176217321213032106175957487a375a3a273827321735471a3715371437197317621732191402130321061a587a375a3217376536352713253714031a621732121306320321043a775a3a273527321736072703287a175a1a471a3713271703121303210) = box27686_7_gram774_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x63b8b39898b6637575a398539543a38296718671857154715371437182718261617587a375a3a273975395439143a382713282718261862176217321213032106175957487a375a3a273827321735471a3715371437197317621732191402130321061a587a375a3217376536352713253714031a621732121306320321043a775a3a273527321736072703287a175a1a471a3713271703121303210 box27686_7_gram774_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x63b8b39898b6637575a398539543a38296718671857154715371437182718261617587a375a3a273975395439143a382713282718261862176217321213032106175957487a375a3a273827321735471a37153714371973176217321 box27686_7_gram774_run32_eq (box27686_7_gram774_run64_eq))

def box27686_7_gram774 : Tree 12 := .close 78 0x63b8b39898b6637575a398539543a38296718671857154715371437182718261617587a375a3a273975395439143a382713282718261862176217321213032106175957487a375a3a273827321735471a3715371437197317621732191402130321061a587a375a3217376536352713253714031a621732121306320321043a775a3a273527321736072703287a175a1a471a3713271703121303210
private theorem box27686_7_gram774_checked : box27686_7_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram758_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram774_run (by decide +kernel)

def box27686_7_gram758 : Tree 12 := .split 11 0x21732130321021732130321021733210217332102130 1 7 (-40853768433246) box27686_7_gram759 box27686_7_gram774
theorem box27686_7_gram758_checked : box27686_7_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram757_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram758_run box27686_7_gram758_left_eq box27686_7_gram758_right_eq box27686_7_gram759_checked box27686_7_gram774_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
