module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1169_right.bind (run row27686Orientation.signs 18 0x61a5a653765363525273321075a3537121303210a9742173637275a154a1a471a3713210))).map Grid.toRows)
private def box27686_16_gram1187_run0 : Option (Grid 12) := box27686_16_gram1187_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1187_run0_eq : (box27686_16_gram1169_right.bind (run row27686Orientation.signs 18 0x61a5a653765363525273321075a3537121303210a9742173637275a154a1a471a3713210)) = box27686_16_gram1187_run0 := by decide +kernel

private theorem box27686_16_gram1187_run : box27686_16_gram1169_right.bind (run row27686Orientation.signs 18 0x61a5a653765363525273321075a3537121303210a9742173637275a154a1a471a3713210) = box27686_16_gram1187_run0 :=
  box27686_16_gram1187_run0_eq

private def box27686_16_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1187_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram1187_left : Option (Grid 12) := box27686_16_gram1187_leftRows.map Grid.ofRows
private theorem box27686_16_gram1187_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1187_run0 0 0 3 7 (51741067376034) false = box27686_16_gram1187_left := by decide +kernel

private def box27686_16_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1187_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram1187_right : Option (Grid 12) := box27686_16_gram1187_rightRows.map Grid.ofRows
private theorem box27686_16_gram1187_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1187_run0 0 0 3 7 (51741067376034) true = box27686_16_gram1187_right := by decide +kernel

private def box27686_16_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1187_left.bind (run row27686Orientation.signs 11 0x957497402130321043a787a375a32173a37153717031))).map Grid.toRows)
private def box27686_16_gram1188_run0 : Option (Grid 12) := box27686_16_gram1188_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1188_run0_eq : (box27686_16_gram1187_left.bind (run row27686Orientation.signs 11 0x957497402130321043a787a375a32173a37153717031)) = box27686_16_gram1188_run0 := by decide +kernel

private theorem box27686_16_gram1188_run : box27686_16_gram1187_left.bind (run row27686Orientation.signs 11 0x957497402130321043a787a375a32173a37153717031) = box27686_16_gram1188_run0 :=
  box27686_16_gram1188_run0_eq

private def box27686_16_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1188_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram1188_left : Option (Grid 12) := box27686_16_gram1188_leftRows.map Grid.ofRows
private theorem box27686_16_gram1188_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1188_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram1188_left := by decide +kernel

private def box27686_16_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1188_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram1188_right : Option (Grid 12) := box27686_16_gram1188_rightRows.map Grid.ofRows
private theorem box27686_16_gram1188_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1188_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram1188_right := by decide +kernel

private def box27686_16_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1188_left.bind (run row27686Orientation.signs 26 0x605264717621a94021308273527332a0a273a05150735371645150314031617587a375a39143a0725471a3715371437170317621))).map Grid.toRows)
private def box27686_16_gram1189_run0 : Option (Grid 12) := box27686_16_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1189_run0_eq : (box27686_16_gram1188_left.bind (run row27686Orientation.signs 26 0x605264717621a94021308273527332a0a273a05150735371645150314031617587a375a39143a0725471a3715371437170317621)) = box27686_16_gram1189_run0 := by decide +kernel

private theorem box27686_16_gram1189_run : box27686_16_gram1188_left.bind (run row27686Orientation.signs 26 0x605264717621a94021308273527332a0a273a05150735371645150314031617587a375a39143a0725471a3715371437170317621) = box27686_16_gram1189_run0 :=
  box27686_16_gram1189_run0_eq

private def box27686_16_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1189_run0 0 0 1 10 (149014207477130) false).map Grid.toRows)
private def box27686_16_gram1189_left : Option (Grid 12) := box27686_16_gram1189_leftRows.map Grid.ofRows
private theorem box27686_16_gram1189_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1189_run0 0 0 1 10 (149014207477130) false = box27686_16_gram1189_left := by decide +kernel

private def box27686_16_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1189_run0 0 0 1 10 (149014207477130) true).map Grid.toRows)
private def box27686_16_gram1189_right : Option (Grid 12) := box27686_16_gram1189_rightRows.map Grid.ofRows
private theorem box27686_16_gram1189_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1189_run0 0 0 1 10 (149014207477130) true = box27686_16_gram1189_right := by decide +kernel

private def box27686_16_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1189_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_16_gram1190_run0 : Option (Grid 12) := box27686_16_gram1190_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1190_run0_eq : (box27686_16_gram1189_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_16_gram1190_run0 := by decide +kernel

private theorem box27686_16_gram1190_run : box27686_16_gram1189_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_16_gram1190_run0 :=
  box27686_16_gram1190_run0_eq

private def box27686_16_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1190_run0 0 0 3 7 (45772335800211) false).map Grid.toRows)
private def box27686_16_gram1190_left : Option (Grid 12) := box27686_16_gram1190_leftRows.map Grid.ofRows
private theorem box27686_16_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1190_run0 0 0 3 7 (45772335800211) false = box27686_16_gram1190_left := by decide +kernel

private def box27686_16_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1190_run0 0 0 3 7 (45772335800211) true).map Grid.toRows)
private def box27686_16_gram1190_right : Option (Grid 12) := box27686_16_gram1190_rightRows.map Grid.ofRows
private theorem box27686_16_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1190_run0 0 0 3 7 (45772335800211) true = box27686_16_gram1190_right := by decide +kernel

private def box27686_16_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1190_left.bind (run row27686Orientation.signs 32 0x536232a063b996b8b39898b6a27352739853954396715471a0519731862176219140213086b998b6617575a390a3857382738173217350739853954382a1967186715471537197314031762132a0a940914021303210617587a375a390a38573a2732173a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_16_gram1191_run0 : Option (Grid 12) := box27686_16_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1191_run0_eq : (box27686_16_gram1190_left.bind (run row27686Orientation.signs 32 0x536232a063b996b8b39898b6a27352739853954396715471a0519731862176219140213086b998b6617575a390a3857382738173217350739853954382a1967186715471537197314031762132a0a940914021303210617587a375a390a38573a2732173a0739143a072a371537143717031)) = box27686_16_gram1191_run0 := by decide +kernel

private def box27686_16_gram1191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1191_run0.bind (run row27686Orientation.signs 25 0x536232a063b996b8b39898b6a27352739853954396715471a0519731862176219140213086b998b6617575a390a385738273))).map Grid.toRows)
private def box27686_16_gram1191_run32 : Option (Grid 12) := box27686_16_gram1191_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1191_run32_eq : (box27686_16_gram1191_run0.bind (run row27686Orientation.signs 25 0x536232a063b996b8b39898b6a27352739853954396715471a0519731862176219140213086b998b6617575a390a385738273)) = box27686_16_gram1191_run32 := by decide +kernel

private theorem box27686_16_gram1191_run : box27686_16_gram1190_left.bind (run row27686Orientation.signs 57 0x536232a063b996b8b39898b6a27352739853954396715471a0519731862176219140213086b998b6617575a390a3857382738173217350739853954382a1967186715471537197314031762132a0a940914021303210617587a375a390a38573a2732173a0739143a072a371537143717031) = box27686_16_gram1191_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x536232a063b996b8b39898b6a27352739853954396715471a0519731862176219140213086b998b6617575a390a3857382738173217350739853954382a1967186715471537197314031762132a0a940914021303210617587a375a390a38573a2732173a0739143a072a371537143717031 box27686_16_gram1191_run0_eq (box27686_16_gram1191_run32_eq)

def box27686_16_gram1191 : Tree 12 := .close 57 0x536232a063b996b8b39898b6a27352739853954396715471a0519731862176219140213086b998b6617575a390a3857382738173217350739853954382a1967186715471537197314031762132a0a940914021303210617587a375a390a38573a2732173a0739143a072a371537143717031
private theorem box27686_16_gram1191_checked : box27686_16_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1190_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1191_run (by decide +kernel)

private def box27686_16_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1190_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a673b792b162763263b9b39898b6b29661a56375b79492a396719731a6218621762192a032a0a940914061a5a2738273817321739853a37282a14031a62132a087a390a38573a2732173a07395439143a072a371537143717031))).map Grid.toRows)
private def box27686_16_gram1192_run0 : Option (Grid 12) := box27686_16_gram1192_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1192_run0_eq : (box27686_16_gram1190_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a673b792b162763263b9b39898b6b29661a56375b79492a396719731a6218621762192a032a0a940914061a5a2738273817321739853a37282a14031a62132a087a390a38573a2732173a07395439143a072a371537143717031)) = box27686_16_gram1192_run0 := by decide +kernel

private def box27686_16_gram1192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1192_run0.bind (run row27686Orientation.signs 17 0x81b6b17661a5b193a673b792b162763263b9b39898b6b29661a56375b79492a39671))).map Grid.toRows)
private def box27686_16_gram1192_run32 : Option (Grid 12) := box27686_16_gram1192_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1192_run32_eq : (box27686_16_gram1192_run0.bind (run row27686Orientation.signs 17 0x81b6b17661a5b193a673b792b162763263b9b39898b6b29661a56375b79492a39671)) = box27686_16_gram1192_run32 := by decide +kernel

private theorem box27686_16_gram1192_run : box27686_16_gram1190_right.bind (run row27686Orientation.signs 49 0x81b6b17661a5b193a673b792b162763263b9b39898b6b29661a56375b79492a396719731a6218621762192a032a0a940914061a5a2738273817321739853a37282a14031a62132a087a390a38573a2732173a07395439143a072a371537143717031) = box27686_16_gram1192_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x81b6b17661a5b193a673b792b162763263b9b39898b6b29661a56375b79492a396719731a6218621762192a032a0a940914061a5a2738273817321739853a37282a14031a62132a087a390a38573a2732173a07395439143a072a371537143717031 box27686_16_gram1192_run0_eq (box27686_16_gram1192_run32_eq)

def box27686_16_gram1192 : Tree 12 := .close 49 0x81b6b17661a5b193a673b792b162763263b9b39898b6b29661a56375b79492a396719731a6218621762192a032a0a940914061a5a2738273817321739853a37282a14031a62132a087a390a38573a2732173a07395439143a072a371537143717031
private theorem box27686_16_gram1192_checked : box27686_16_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1190_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1192_run (by decide +kernel)

def box27686_16_gram1190 : Tree 12 := .split 2 0x87a175a1 3 7 (45772335800211) box27686_16_gram1191 box27686_16_gram1192
private theorem box27686_16_gram1190_checked : box27686_16_gram1190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1189_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1190_run box27686_16_gram1190_left_eq box27686_16_gram1190_right_eq box27686_16_gram1191_checked box27686_16_gram1192_checked

private def box27686_16_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1189_right.bind (run row27686Orientation.signs 32 0x96b898b698a282a1862192a0a9409640213086b921a798b6617590a3a2738273817382a1967164719731a03186217621602132a06490a9409840964091402130321084a781a721a76475617587a375a390a380a3a2739753954387a154a182a180a1a471a371a031))).map Grid.toRows)
private def box27686_16_gram1193_run0 : Option (Grid 12) := box27686_16_gram1193_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1193_run0_eq : (box27686_16_gram1189_right.bind (run row27686Orientation.signs 32 0x96b898b698a282a1862192a0a9409640213086b921a798b6617590a3a2738273817382a1967164719731a03186217621602132a06490a9409840964091402130321084a781a721a76475617587a375a390a380a3a2739753954387a154a182a180a1a471a371a031)) = box27686_16_gram1193_run0 := by decide +kernel

private def box27686_16_gram1193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1193_run0.bind (run row27686Orientation.signs 20 0x96b898b698a282a1862192a0a9409640213086b921a798b6617590a3a2738273817382a196716471))).map Grid.toRows)
private def box27686_16_gram1193_run32 : Option (Grid 12) := box27686_16_gram1193_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1193_run32_eq : (box27686_16_gram1193_run0.bind (run row27686Orientation.signs 20 0x96b898b698a282a1862192a0a9409640213086b921a798b6617590a3a2738273817382a196716471)) = box27686_16_gram1193_run32 := by decide +kernel

private theorem box27686_16_gram1193_run : box27686_16_gram1189_right.bind (run row27686Orientation.signs 52 0x96b898b698a282a1862192a0a9409640213086b921a798b6617590a3a2738273817382a1967164719731a03186217621602132a06490a9409840964091402130321084a781a721a76475617587a375a390a380a3a2739753954387a154a182a180a1a471a371a031) = box27686_16_gram1193_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96b898b698a282a1862192a0a9409640213086b921a798b6617590a3a2738273817382a1967164719731a03186217621602132a06490a9409840964091402130321084a781a721a76475617587a375a390a380a3a2739753954387a154a182a180a1a471a371a031 box27686_16_gram1193_run0_eq (box27686_16_gram1193_run32_eq)

def box27686_16_gram1193 : Tree 12 := .close 52 0x96b898b698a282a1862192a0a9409640213086b921a798b6617590a3a2738273817382a1967164719731a03186217621602132a06490a9409840964091402130321084a781a721a76475617587a375a390a380a3a2739753954387a154a182a180a1a471a371a031
private theorem box27686_16_gram1193_checked : box27686_16_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1189_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1193_run (by decide +kernel)

def box27686_16_gram1189 : Tree 12 := .split 26 0x605264717621a94021308273527332a0a273a05150735371645150314031617587a375a39143a0725471a3715371437170317621 1 10 (149014207477130) box27686_16_gram1190 box27686_16_gram1193
private theorem box27686_16_gram1189_checked : box27686_16_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1188_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1189_run box27686_16_gram1189_left_eq box27686_16_gram1189_right_eq box27686_16_gram1190_checked box27686_16_gram1193_checked

private def box27686_16_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1188_right.bind (run row27686Orientation.signs 32 0x63b9b376b375b781b571637176212130321063b9b39898b6b17696756175b794957475a3b1939853975395439143b16287a154a1b78196718671537176212130321043a761759574a17487a375a3857321739753954387a1a4715471a371537143717621))).map Grid.toRows)
private def box27686_16_gram1194_run0 : Option (Grid 12) := box27686_16_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1194_run0_eq : (box27686_16_gram1188_right.bind (run row27686Orientation.signs 32 0x63b9b376b375b781b571637176212130321063b9b39898b6b17696756175b794957475a3b1939853975395439143b16287a154a1b78196718671537176212130321043a761759574a17487a375a3857321739753954387a1a4715471a371537143717621)) = box27686_16_gram1194_run0 := by decide +kernel

private def box27686_16_gram1194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1194_run0.bind (run row27686Orientation.signs 18 0x63b9b376b375b781b571637176212130321063b9b39898b6b17696756175b794957475a3))).map Grid.toRows)
private def box27686_16_gram1194_run32 : Option (Grid 12) := box27686_16_gram1194_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1194_run32_eq : (box27686_16_gram1194_run0.bind (run row27686Orientation.signs 18 0x63b9b376b375b781b571637176212130321063b9b39898b6b17696756175b794957475a3)) = box27686_16_gram1194_run32 := by decide +kernel

private theorem box27686_16_gram1194_run : box27686_16_gram1188_right.bind (run row27686Orientation.signs 50 0x63b9b376b375b781b571637176212130321063b9b39898b6b17696756175b794957475a3b1939853975395439143b16287a154a1b78196718671537176212130321043a761759574a17487a375a3857321739753954387a1a4715471a371537143717621) = box27686_16_gram1194_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b9b376b375b781b571637176212130321063b9b39898b6b17696756175b794957475a3b1939853975395439143b16287a154a1b78196718671537176212130321043a761759574a17487a375a3857321739753954387a1a4715471a371537143717621 box27686_16_gram1194_run0_eq (box27686_16_gram1194_run32_eq)

def box27686_16_gram1194 : Tree 12 := .close 50 0x63b9b376b375b781b571637176212130321063b9b39898b6b17696756175b794957475a3b1939853975395439143b16287a154a1b78196718671537176212130321043a761759574a17487a375a3857321739753954387a1a4715471a371537143717621
private theorem box27686_16_gram1194_checked : box27686_16_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1188_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1194_run (by decide +kernel)

def box27686_16_gram1188 : Tree 12 := .split 11 0x957497402130321043a787a375a32173a37153717031 1 7 (-33774600269927) box27686_16_gram1189 box27686_16_gram1194
private theorem box27686_16_gram1188_checked : box27686_16_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1187_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1188_run box27686_16_gram1188_left_eq box27686_16_gram1188_right_eq box27686_16_gram1189_checked box27686_16_gram1194_checked

private def box27686_16_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1187_right.bind (run row27686Orientation.signs 8 0x2130321021303210213043a7a2732173))).map Grid.toRows)
private def box27686_16_gram1195_run0 : Option (Grid 12) := box27686_16_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1195_run0_eq : (box27686_16_gram1187_right.bind (run row27686Orientation.signs 8 0x2130321021303210213043a7a2732173)) = box27686_16_gram1195_run0 := by decide +kernel

private theorem box27686_16_gram1195_run : box27686_16_gram1187_right.bind (run row27686Orientation.signs 8 0x2130321021303210213043a7a2732173) = box27686_16_gram1195_run0 :=
  box27686_16_gram1195_run0_eq

private def box27686_16_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1195_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram1195_left : Option (Grid 12) := box27686_16_gram1195_leftRows.map Grid.ofRows
private theorem box27686_16_gram1195_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1195_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram1195_left := by decide +kernel

private def box27686_16_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1195_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram1195_right : Option (Grid 12) := box27686_16_gram1195_rightRows.map Grid.ofRows
private theorem box27686_16_gram1195_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1195_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram1195_right := by decide +kernel

private def box27686_16_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1195_left.bind (run row27686Orientation.signs 20 0x76216175a372762132a0a94021a7a2732173a37232a0a273a372403132a0a073a072a37143717031))).map Grid.toRows)
private def box27686_16_gram1196_run0 : Option (Grid 12) := box27686_16_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1196_run0_eq : (box27686_16_gram1195_left.bind (run row27686Orientation.signs 20 0x76216175a372762132a0a94021a7a2732173a37232a0a273a372403132a0a073a072a37143717031)) = box27686_16_gram1196_run0 := by decide +kernel

private theorem box27686_16_gram1196_run : box27686_16_gram1195_left.bind (run row27686Orientation.signs 20 0x76216175a372762132a0a94021a7a2732173a37232a0a273a372403132a0a073a072a37143717031) = box27686_16_gram1196_run0 :=
  box27686_16_gram1196_run0_eq

private def box27686_16_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1196_run0 0 0 1 10 (149014207477130) false).map Grid.toRows)
private def box27686_16_gram1196_left : Option (Grid 12) := box27686_16_gram1196_leftRows.map Grid.ofRows
private theorem box27686_16_gram1196_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1196_run0 0 0 1 10 (149014207477130) false = box27686_16_gram1196_left := by decide +kernel

private def box27686_16_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1196_run0 0 0 1 10 (149014207477130) true).map Grid.toRows)
private def box27686_16_gram1196_right : Option (Grid 12) := box27686_16_gram1196_rightRows.map Grid.ofRows
private theorem box27686_16_gram1196_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1196_run0 0 0 1 10 (149014207477130) true = box27686_16_gram1196_right := by decide +kernel

private def box27686_16_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1196_left.bind (run row27686Orientation.signs 15 0x32a087a3a273a372a05132a05073a0517051507353717051507387a175a1))).map Grid.toRows)
private def box27686_16_gram1197_run0 : Option (Grid 12) := box27686_16_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1197_run0_eq : (box27686_16_gram1196_left.bind (run row27686Orientation.signs 15 0x32a087a3a273a372a05132a05073a0517051507353717051507387a175a1)) = box27686_16_gram1197_run0 := by decide +kernel

private theorem box27686_16_gram1197_run : box27686_16_gram1196_left.bind (run row27686Orientation.signs 15 0x32a087a3a273a372a05132a05073a0517051507353717051507387a175a1) = box27686_16_gram1197_run0 :=
  box27686_16_gram1197_run0_eq

private def box27686_16_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1197_run0 0 0 3 7 (57709798951857) false).map Grid.toRows)
private def box27686_16_gram1197_left : Option (Grid 12) := box27686_16_gram1197_leftRows.map Grid.ofRows
private theorem box27686_16_gram1197_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1197_run0 0 0 3 7 (57709798951857) false = box27686_16_gram1197_left := by decide +kernel

private def box27686_16_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1197_run0 0 0 3 7 (57709798951857) true).map Grid.toRows)
private def box27686_16_gram1197_right : Option (Grid 12) := box27686_16_gram1197_rightRows.map Grid.ofRows
private theorem box27686_16_gram1197_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1197_run0 0 0 3 7 (57709798951857) true = box27686_16_gram1197_right := by decide +kernel

private def box27686_16_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1197_left.bind (run row27686Orientation.signs 28 0x96b898b696719731862176219840914084a7617587a382a390a380a3a273827381732173a37232a087a3a273a0739143a072a37143717031))).map Grid.toRows)
private def box27686_16_gram1198_run0 : Option (Grid 12) := box27686_16_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1198_run0_eq : (box27686_16_gram1197_left.bind (run row27686Orientation.signs 28 0x96b898b696719731862176219840914084a7617587a382a390a380a3a273827381732173a37232a087a3a273a0739143a072a37143717031)) = box27686_16_gram1198_run0 := by decide +kernel

private theorem box27686_16_gram1198_run : box27686_16_gram1197_left.bind (run row27686Orientation.signs 28 0x96b898b696719731862176219840914084a7617587a382a390a380a3a273827381732173a37232a087a3a273a0739143a072a37143717031) = box27686_16_gram1198_run0 :=
  box27686_16_gram1198_run0_eq

def box27686_16_gram1198 : Tree 12 := .close 28 0x96b898b696719731862176219840914084a7617587a382a390a380a3a273827381732173a37232a087a3a273a0739143a072a37143717031
private theorem box27686_16_gram1198_checked : box27686_16_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1197_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1198_run (by decide +kernel)

private def box27686_16_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1197_right.bind (run row27686Orientation.signs 21 0x96b898b69671973186217621984084a721a7617587a382a390a380a3a273827321739143a372a3714371))).map Grid.toRows)
private def box27686_16_gram1199_run0 : Option (Grid 12) := box27686_16_gram1199_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1199_run0_eq : (box27686_16_gram1197_right.bind (run row27686Orientation.signs 21 0x96b898b69671973186217621984084a721a7617587a382a390a380a3a273827321739143a372a3714371)) = box27686_16_gram1199_run0 := by decide +kernel

private theorem box27686_16_gram1199_run : box27686_16_gram1197_right.bind (run row27686Orientation.signs 21 0x96b898b69671973186217621984084a721a7617587a382a390a380a3a273827321739143a372a3714371) = box27686_16_gram1199_run0 :=
  box27686_16_gram1199_run0_eq

def box27686_16_gram1199 : Tree 12 := .close 21 0x96b898b69671973186217621984084a721a7617587a382a390a380a3a273827321739143a372a3714371
private theorem box27686_16_gram1199_checked : box27686_16_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1197_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1199_run (by decide +kernel)

def box27686_16_gram1197 : Tree 12 := .split 15 0x32a087a3a273a372a05132a05073a0517051507353717051507387a175a1 3 7 (57709798951857) box27686_16_gram1198 box27686_16_gram1199
private theorem box27686_16_gram1197_checked : box27686_16_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1196_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1197_run box27686_16_gram1197_left_eq box27686_16_gram1197_right_eq box27686_16_gram1198_checked box27686_16_gram1199_checked

private def box27686_16_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1196_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b832a781a721a798b68675617587a396a375a382a38573a2738273a372857163715371a6217621a321632132a0a94098402130321084a782a732a721a7617587a390a380a3a27387a175a180a1a371a031))).map Grid.toRows)
private def box27686_16_gram1200_run0 : Option (Grid 12) := box27686_16_gram1200_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1200_run0_eq : (box27686_16_gram1196_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b832a781a721a798b68675617587a396a375a382a38573a2738273a372857163715371a6217621a321632132a0a94098402130321084a782a732a721a7617587a390a380a3a27387a175a180a1a371a031)) = box27686_16_gram1200_run0 := by decide +kernel

private def box27686_16_gram1200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1200_run0.bind (run row27686Orientation.signs 13 0x86212130321086b996b832a781a721a798b68675617587a396a3))).map Grid.toRows)
private def box27686_16_gram1200_run32 : Option (Grid 12) := box27686_16_gram1200_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1200_run32_eq : (box27686_16_gram1200_run0.bind (run row27686Orientation.signs 13 0x86212130321086b996b832a781a721a798b68675617587a396a3)) = box27686_16_gram1200_run32 := by decide +kernel

private theorem box27686_16_gram1200_run : box27686_16_gram1196_right.bind (run row27686Orientation.signs 45 0x86212130321086b996b832a781a721a798b68675617587a396a375a382a38573a2738273a372857163715371a6217621a321632132a0a94098402130321084a782a732a721a7617587a390a380a3a27387a175a180a1a371a031) = box27686_16_gram1200_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86212130321086b996b832a781a721a798b68675617587a396a375a382a38573a2738273a372857163715371a6217621a321632132a0a94098402130321084a782a732a721a7617587a390a380a3a27387a175a180a1a371a031 box27686_16_gram1200_run0_eq (box27686_16_gram1200_run32_eq)

def box27686_16_gram1200 : Tree 12 := .close 45 0x86212130321086b996b832a781a721a798b68675617587a396a375a382a38573a2738273a372857163715371a6217621a321632132a0a94098402130321084a782a732a721a7617587a390a380a3a27387a175a180a1a371a031
private theorem box27686_16_gram1200_checked : box27686_16_gram1200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1196_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1200_run (by decide +kernel)

def box27686_16_gram1196 : Tree 12 := .split 20 0x76216175a372762132a0a94021a7a2732173a37232a0a273a372403132a0a073a072a37143717031 1 10 (149014207477130) box27686_16_gram1197 box27686_16_gram1200
private theorem box27686_16_gram1196_checked : box27686_16_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1195_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1196_run box27686_16_gram1196_left_eq box27686_16_gram1196_right_eq box27686_16_gram1197_checked box27686_16_gram1200_checked

private def box27686_16_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1195_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6867163717621984096402130321084a721a76475617587a375a380a3a2738073a37287a164a154a1a47164714031a6217621602132a02130321021a76175a17475a3a273a073a072a3715371437170317621))).map Grid.toRows)
private def box27686_16_gram1201_run0 : Option (Grid 12) := box27686_16_gram1201_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1201_run0_eq : (box27686_16_gram1195_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6867163717621984096402130321084a721a76475617587a375a380a3a2738073a37287a164a154a1a47164714031a6217621602132a02130321021a76175a17475a3a273a073a072a3715371437170317621)) = box27686_16_gram1201_run0 := by decide +kernel

private def box27686_16_gram1201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1201_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6867163717621984096402130321084a721a7))).map Grid.toRows)
private def box27686_16_gram1201_run32 : Option (Grid 12) := box27686_16_gram1201_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1201_run32_eq : (box27686_16_gram1201_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6867163717621984096402130321084a721a7)) = box27686_16_gram1201_run32 := by decide +kernel

private theorem box27686_16_gram1201_run : box27686_16_gram1195_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b6867163717621984096402130321084a721a76475617587a375a380a3a2738073a37287a164a154a1a47164714031a6217621602132a02130321021a76175a17475a3a273a073a072a3715371437170317621) = box27686_16_gram1201_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b6867163717621984096402130321084a721a76475617587a375a380a3a2738073a37287a164a154a1a47164714031a6217621602132a02130321021a76175a17475a3a273a073a072a3715371437170317621 box27686_16_gram1201_run0_eq (box27686_16_gram1201_run32_eq)

def box27686_16_gram1201 : Tree 12 := .close 45 0x63b996b8b39898b6867163717621984096402130321084a721a76475617587a375a380a3a2738073a37287a164a154a1a47164714031a6217621602132a02130321021a76175a17475a3a273a073a072a3715371437170317621
private theorem box27686_16_gram1201_checked : box27686_16_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1195_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1201_run (by decide +kernel)

def box27686_16_gram1195 : Tree 12 := .split 8 0x2130321021303210213043a7a2732173 1 7 (-33774600269927) box27686_16_gram1196 box27686_16_gram1201
private theorem box27686_16_gram1195_checked : box27686_16_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1187_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1195_run box27686_16_gram1195_left_eq box27686_16_gram1195_right_eq box27686_16_gram1196_checked box27686_16_gram1201_checked

def box27686_16_gram1187 : Tree 12 := .split 18 0x61a5a653765363525273321075a3537121303210a9742173637275a154a1a471a3713210 3 7 (51741067376034) box27686_16_gram1188 box27686_16_gram1195
theorem box27686_16_gram1187_checked : box27686_16_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1169_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1187_run box27686_16_gram1187_left_eq box27686_16_gram1187_right_eq box27686_16_gram1188_checked box27686_16_gram1195_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
