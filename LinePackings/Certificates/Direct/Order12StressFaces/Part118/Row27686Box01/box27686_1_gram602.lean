module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram574_right.bind (run row27686Orientation.signs 16 0x2130321075a32173321021739230213032102173213032102173a351a9312130))).map Grid.toRows)
private def box27686_1_gram602_run0 : Option (Grid 12) := box27686_1_gram602_run0Rows.map Grid.ofRows
private theorem box27686_1_gram602_run0_eq : (box27686_1_gram574_right.bind (run row27686Orientation.signs 16 0x2130321075a32173321021739230213032102173213032102173a351a9312130)) = box27686_1_gram602_run0 := by decide +kernel

private theorem box27686_1_gram602_run : box27686_1_gram574_right.bind (run row27686Orientation.signs 16 0x2130321075a32173321021739230213032102173213032102173a351a9312130) = box27686_1_gram602_run0 :=
  box27686_1_gram602_run0_eq

private def box27686_1_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram602_run0 0 0 3 7 (34148023756720) false).map Grid.toRows)
private def box27686_1_gram602_left : Option (Grid 12) := box27686_1_gram602_leftRows.map Grid.ofRows
private theorem box27686_1_gram602_left_eq : splitChild? row27686Orientation.signs box27686_1_gram602_run0 0 0 3 7 (34148023756720) false = box27686_1_gram602_left := by decide +kernel

private def box27686_1_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram602_run0 0 0 3 7 (34148023756720) true).map Grid.toRows)
private def box27686_1_gram602_right : Option (Grid 12) := box27686_1_gram602_rightRows.map Grid.ofRows
private theorem box27686_1_gram602_right_eq : splitChild? row27686Orientation.signs box27686_1_gram602_run0 0 0 3 7 (34148023756720) true = box27686_1_gram602_right := by decide +kernel

private def box27686_1_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram602_left.bind (run row27686Orientation.signs 32 0xa072a471a03170314031213032106475437575a32173a132713254a15471a3716451213032106175a13254a176212130321043a771a3a273217376a26152a471a3715371a6212130321061a5a675a17571a3a27352732173a3712130321075a371a32173a371537121303210))).map Grid.toRows)
private def box27686_1_gram603_run0 : Option (Grid 12) := box27686_1_gram603_run0Rows.map Grid.ofRows
private theorem box27686_1_gram603_run0_eq : (box27686_1_gram602_left.bind (run row27686Orientation.signs 32 0xa072a471a03170314031213032106475437575a32173a132713254a15471a3716451213032106175a13254a176212130321043a771a3a273217376a26152a471a3715371a6212130321061a5a675a17571a3a27352732173a3712130321075a371a32173a371537121303210)) = box27686_1_gram603_run0 := by decide +kernel

private def box27686_1_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram603_run0.bind (run row27686Orientation.signs 22 0xa072a471a03170314031213032106475437575a32173a132713254a15471a3716451213032106175a13254a1))).map Grid.toRows)
private def box27686_1_gram603_run32 : Option (Grid 12) := box27686_1_gram603_run32Rows.map Grid.ofRows
private theorem box27686_1_gram603_run32_eq : (box27686_1_gram603_run0.bind (run row27686Orientation.signs 22 0xa072a471a03170314031213032106475437575a32173a132713254a15471a3716451213032106175a13254a1)) = box27686_1_gram603_run32 := by decide +kernel

private theorem box27686_1_gram603_run : box27686_1_gram602_left.bind (run row27686Orientation.signs 54 0xa072a471a03170314031213032106475437575a32173a132713254a15471a3716451213032106175a13254a176212130321043a771a3a273217376a26152a471a3715371a6212130321061a5a675a17571a3a27352732173a3712130321075a371a32173a371537121303210) = box27686_1_gram603_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xa072a471a03170314031213032106475437575a32173a132713254a15471a3716451213032106175a13254a176212130321043a771a3a273217376a26152a471a3715371a6212130321061a5a675a17571a3a27352732173a3712130321075a371a32173a371537121303210 box27686_1_gram603_run0_eq (box27686_1_gram603_run32_eq)

private def box27686_1_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram603_run32 0 0 1 7 (-43361249909155) false).map Grid.toRows)
private def box27686_1_gram603_left : Option (Grid 12) := box27686_1_gram603_leftRows.map Grid.ofRows
private theorem box27686_1_gram603_left_eq : splitChild? row27686Orientation.signs box27686_1_gram603_run32 0 0 1 7 (-43361249909155) false = box27686_1_gram603_left := by decide +kernel

private def box27686_1_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram603_run32 0 0 1 7 (-43361249909155) true).map Grid.toRows)
private def box27686_1_gram603_right : Option (Grid 12) := box27686_1_gram603_rightRows.map Grid.ofRows
private theorem box27686_1_gram603_right_eq : splitChild? row27686Orientation.signs box27686_1_gram603_run32 0 0 1 7 (-43361249909155) true = box27686_1_gram603_right := by decide +kernel

private def box27686_1_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram603_left.bind (run row27686Orientation.signs 32 0x765376416490961063b9b39898b66175609490a3649296718671647197414231403176216021a9409840914084a742a7617587a375a392a390a380a3a27380739143a07287a1a37153714371973170317621a9409140))).map Grid.toRows)
private def box27686_1_gram604_run0 : Option (Grid 12) := box27686_1_gram604_run0Rows.map Grid.ofRows
private theorem box27686_1_gram604_run0_eq : (box27686_1_gram603_left.bind (run row27686Orientation.signs 32 0x765376416490961063b9b39898b66175609490a3649296718671647197414231403176216021a9409840914084a742a7617587a375a392a390a380a3a27380739143a07287a1a37153714371973170317621a9409140)) = box27686_1_gram604_run0 := by decide +kernel

private def box27686_1_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram604_run0.bind (run row27686Orientation.signs 11 0x765376416490961063b9b39898b66175609490a36492))).map Grid.toRows)
private def box27686_1_gram604_run32 : Option (Grid 12) := box27686_1_gram604_run32Rows.map Grid.ofRows
private theorem box27686_1_gram604_run32_eq : (box27686_1_gram604_run0.bind (run row27686Orientation.signs 11 0x765376416490961063b9b39898b66175609490a36492)) = box27686_1_gram604_run32 := by decide +kernel

private theorem box27686_1_gram604_run : box27686_1_gram603_left.bind (run row27686Orientation.signs 43 0x765376416490961063b9b39898b66175609490a3649296718671647197414231403176216021a9409840914084a742a7617587a375a392a390a380a3a27380739143a07287a1a37153714371973170317621a9409140) = box27686_1_gram604_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x765376416490961063b9b39898b66175609490a3649296718671647197414231403176216021a9409840914084a742a7617587a375a392a390a380a3a27380739143a07287a1a37153714371973170317621a9409140 box27686_1_gram604_run0_eq (box27686_1_gram604_run32_eq)

def box27686_1_gram604 : Tree 12 := .close 43 0x765376416490961063b9b39898b66175609490a3649296718671647197414231403176216021a9409840914084a742a7617587a375a392a390a380a3a27380739143a07287a1a37153714371973170317621a9409140
private theorem box27686_1_gram604_checked : box27686_1_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram603_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram604_run (by decide +kernel)

private def box27686_1_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram603_right.bind (run row27686Orientation.signs 14 0x63b8b3756375b79497a375a3b783637287a18671a37153717621a940))).map Grid.toRows)
private def box27686_1_gram605_run0 : Option (Grid 12) := box27686_1_gram605_run0Rows.map Grid.ofRows
private theorem box27686_1_gram605_run0_eq : (box27686_1_gram603_right.bind (run row27686Orientation.signs 14 0x63b8b3756375b79497a375a3b783637287a18671a37153717621a940)) = box27686_1_gram605_run0 := by decide +kernel

private theorem box27686_1_gram605_run : box27686_1_gram603_right.bind (run row27686Orientation.signs 14 0x63b8b3756375b79497a375a3b783637287a18671a37153717621a940) = box27686_1_gram605_run0 :=
  box27686_1_gram605_run0_eq

def box27686_1_gram605 : Tree 12 := .close 14 0x63b8b3756375b79497a375a3b783637287a18671a37153717621a940
private theorem box27686_1_gram605_checked : box27686_1_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram603_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram605_run (by decide +kernel)

def box27686_1_gram603 : Tree 12 := .split 54 0xa072a471a03170314031213032106475437575a32173a132713254a15471a3716451213032106175a13254a176212130321043a771a3a273217376a26152a471a3715371a6212130321061a5a675a17571a3a27352732173a3712130321075a371a32173a371537121303210 1 7 (-43361249909155) box27686_1_gram604 box27686_1_gram605
private theorem box27686_1_gram603_checked : box27686_1_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram602_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram603_run box27686_1_gram603_left_eq box27686_1_gram603_right_eq box27686_1_gram604_checked box27686_1_gram605_checked

private def box27686_1_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram602_right.bind (run row27686Orientation.signs 32 0x21a7a27352732130321021a7a2732130321021a7a273321021a7a2732130321021a775a3a273a37153712130321043a721a771a575a3a2736372a37153712130321021a771a575a3a27376a2a471a37153712130321071a575a3a2732173a37121303210))).map Grid.toRows)
private def box27686_1_gram606_run0 : Option (Grid 12) := box27686_1_gram606_run0Rows.map Grid.ofRows
private theorem box27686_1_gram606_run0_eq : (box27686_1_gram602_right.bind (run row27686Orientation.signs 32 0x21a7a27352732130321021a7a2732130321021a7a273321021a7a2732130321021a775a3a273a37153712130321043a721a771a575a3a2736372a37153712130321021a771a575a3a27376a2a471a37153712130321071a575a3a2732173a37121303210)) = box27686_1_gram606_run0 := by decide +kernel

private def box27686_1_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram606_run0.bind (run row27686Orientation.signs 18 0x21a7a27352732130321021a7a2732130321021a7a273321021a7a2732130321021a775a3))).map Grid.toRows)
private def box27686_1_gram606_run32 : Option (Grid 12) := box27686_1_gram606_run32Rows.map Grid.ofRows
private theorem box27686_1_gram606_run32_eq : (box27686_1_gram606_run0.bind (run row27686Orientation.signs 18 0x21a7a27352732130321021a7a2732130321021a7a273321021a7a2732130321021a775a3)) = box27686_1_gram606_run32 := by decide +kernel

private theorem box27686_1_gram606_run : box27686_1_gram602_right.bind (run row27686Orientation.signs 50 0x21a7a27352732130321021a7a2732130321021a7a273321021a7a2732130321021a775a3a273a37153712130321043a721a771a575a3a2736372a37153712130321021a771a575a3a27376a2a471a37153712130321071a575a3a2732173a37121303210) = box27686_1_gram606_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x21a7a27352732130321021a7a2732130321021a7a273321021a7a2732130321021a775a3a273a37153712130321043a721a771a575a3a2736372a37153712130321021a771a575a3a27376a2a471a37153712130321071a575a3a2732173a37121303210 box27686_1_gram606_run0_eq (box27686_1_gram606_run32_eq)

private def box27686_1_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram606_run32 0 0 1 7 (-41102347423815) false).map Grid.toRows)
private def box27686_1_gram606_left : Option (Grid 12) := box27686_1_gram606_leftRows.map Grid.ofRows
private theorem box27686_1_gram606_left_eq : splitChild? row27686Orientation.signs box27686_1_gram606_run32 0 0 1 7 (-41102347423815) false = box27686_1_gram606_left := by decide +kernel

private def box27686_1_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram606_run32 0 0 1 7 (-41102347423815) true).map Grid.toRows)
private def box27686_1_gram606_right : Option (Grid 12) := box27686_1_gram606_rightRows.map Grid.ofRows
private theorem box27686_1_gram606_right_eq : splitChild? row27686Orientation.signs box27686_1_gram606_run32 0 0 1 7 (-41102347423815) true = box27686_1_gram606_right := by decide +kernel

private def box27686_1_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram606_left.bind (run row27686Orientation.signs 31 0x76a26052a62121a761a5a27352735041a6212130321061a550314031a6212130321021a761a5a675a17575a3a273a653a07263525471a371537170313210))).map Grid.toRows)
private def box27686_1_gram607_run0 : Option (Grid 12) := box27686_1_gram607_run0Rows.map Grid.ofRows
private theorem box27686_1_gram607_run0_eq : (box27686_1_gram606_left.bind (run row27686Orientation.signs 31 0x76a26052a62121a761a5a27352735041a6212130321061a550314031a6212130321021a761a5a675a17575a3a273a653a07263525471a371537170313210)) = box27686_1_gram607_run0 := by decide +kernel

private theorem box27686_1_gram607_run : box27686_1_gram606_left.bind (run row27686Orientation.signs 31 0x76a26052a62121a761a5a27352735041a6212130321061a550314031a6212130321021a761a5a675a17575a3a273a653a07263525471a371537170313210) = box27686_1_gram607_run0 :=
  box27686_1_gram607_run0_eq

private def box27686_1_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram607_run0 0 0 1 10 (170653384899873) false).map Grid.toRows)
private def box27686_1_gram607_left : Option (Grid 12) := box27686_1_gram607_leftRows.map Grid.ofRows
private theorem box27686_1_gram607_left_eq : splitChild? row27686Orientation.signs box27686_1_gram607_run0 0 0 1 10 (170653384899873) false = box27686_1_gram607_left := by decide +kernel

private def box27686_1_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram607_run0 0 0 1 10 (170653384899873) true).map Grid.toRows)
private def box27686_1_gram607_right : Option (Grid 12) := box27686_1_gram607_rightRows.map Grid.ofRows
private theorem box27686_1_gram607_right_eq : splitChild? row27686Orientation.signs box27686_1_gram607_run0 0 0 1 10 (170653384899873) true = box27686_1_gram607_right := by decide +kernel

private def box27686_1_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram607_left.bind (run row27686Orientation.signs 6 0x617587a175a1a471a0317621))).map Grid.toRows)
private def box27686_1_gram608_run0 : Option (Grid 12) := box27686_1_gram608_run0Rows.map Grid.ofRows
private theorem box27686_1_gram608_run0_eq : (box27686_1_gram607_left.bind (run row27686Orientation.signs 6 0x617587a175a1a471a0317621)) = box27686_1_gram608_run0 := by decide +kernel

private theorem box27686_1_gram608_run : box27686_1_gram607_left.bind (run row27686Orientation.signs 6 0x617587a175a1a471a0317621) = box27686_1_gram608_run0 :=
  box27686_1_gram608_run0_eq

private def box27686_1_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram608_run0 0 0 3 7 (46291544848772) false).map Grid.toRows)
private def box27686_1_gram608_left : Option (Grid 12) := box27686_1_gram608_leftRows.map Grid.ofRows
private theorem box27686_1_gram608_left_eq : splitChild? row27686Orientation.signs box27686_1_gram608_run0 0 0 3 7 (46291544848772) false = box27686_1_gram608_left := by decide +kernel

private def box27686_1_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram608_run0 0 0 3 7 (46291544848772) true).map Grid.toRows)
private def box27686_1_gram608_right : Option (Grid 12) := box27686_1_gram608_rightRows.map Grid.ofRows
private theorem box27686_1_gram608_right_eq : splitChild? row27686Orientation.signs box27686_1_gram608_run0 0 0 3 7 (46291544848772) true = box27686_1_gram608_right := by decide +kernel

private def box27686_1_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram608_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a590a364929671974197314231a62186217621602192a0a94098409140213042a721a761a592a390a380a3a2738273807391438261a651a0314031a62132a0a9402130321084a743a721a7617587a375a3a2738273a072a371537143717031))).map Grid.toRows)
private def box27686_1_gram609_run0 : Option (Grid 12) := box27686_1_gram609_run0Rows.map Grid.ofRows
private theorem box27686_1_gram609_run0_eq : (box27686_1_gram608_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a590a364929671974197314231a62186217621602192a0a94098409140213042a721a761a592a390a380a3a2738273807391438261a651a0314031a62132a0a9402130321084a743a721a7617587a375a3a2738273a072a371537143717031)) = box27686_1_gram609_run0 := by decide +kernel

private def box27686_1_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram609_run0.bind (run row27686Orientation.signs 22 0x6431649063b996b8b39898b661a590a364929671974197314231a62186217621602192a0a940984091402130))).map Grid.toRows)
private def box27686_1_gram609_run32 : Option (Grid 12) := box27686_1_gram609_run32Rows.map Grid.ofRows
private theorem box27686_1_gram609_run32_eq : (box27686_1_gram609_run0.bind (run row27686Orientation.signs 22 0x6431649063b996b8b39898b661a590a364929671974197314231a62186217621602192a0a940984091402130)) = box27686_1_gram609_run32 := by decide +kernel

private theorem box27686_1_gram609_run : box27686_1_gram608_left.bind (run row27686Orientation.signs 54 0x6431649063b996b8b39898b661a590a364929671974197314231a62186217621602192a0a94098409140213042a721a761a592a390a380a3a2738273807391438261a651a0314031a62132a0a9402130321084a743a721a7617587a375a3a2738273a072a371537143717031) = box27686_1_gram609_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x6431649063b996b8b39898b661a590a364929671974197314231a62186217621602192a0a94098409140213042a721a761a592a390a380a3a2738273807391438261a651a0314031a62132a0a9402130321084a743a721a7617587a375a3a2738273a072a371537143717031 box27686_1_gram609_run0_eq (box27686_1_gram609_run32_eq)

def box27686_1_gram609 : Tree 12 := .close 54 0x6431649063b996b8b39898b661a590a364929671974197314231a62186217621602192a0a94098409140213042a721a761a592a390a380a3a2738273807391438261a651a0314031a62132a0a9402130321084a743a721a7617587a375a3a2738273a072a371537143717031
private theorem box27686_1_gram609_checked : box27686_1_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram608_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram609_run (by decide +kernel)

private def box27686_1_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram608_right.bind (run row27686Orientation.signs 32 0x862186b996b821a798b661a582a3a273827381732173a3729671826197419731a6218621762132a09840914084a721a7617587a375a390a380a3a2738273217380739143a3728261a03140318621762132a0a9402130321043a721a787a3a2738273a372a072a37143717031))).map Grid.toRows)
private def box27686_1_gram610_run0 : Option (Grid 12) := box27686_1_gram610_run0Rows.map Grid.ofRows
private theorem box27686_1_gram610_run0_eq : (box27686_1_gram608_right.bind (run row27686Orientation.signs 32 0x862186b996b821a798b661a582a3a273827381732173a3729671826197419731a6218621762132a09840914084a721a7617587a375a390a380a3a2738273217380739143a3728261a03140318621762132a0a9402130321043a721a787a3a2738273a372a072a37143717031)) = box27686_1_gram610_run0 := by decide +kernel

private def box27686_1_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram610_run0.bind (run row27686Orientation.signs 22 0x862186b996b821a798b661a582a3a273827381732173a3729671826197419731a6218621762132a098409140))).map Grid.toRows)
private def box27686_1_gram610_run32 : Option (Grid 12) := box27686_1_gram610_run32Rows.map Grid.ofRows
private theorem box27686_1_gram610_run32_eq : (box27686_1_gram610_run0.bind (run row27686Orientation.signs 22 0x862186b996b821a798b661a582a3a273827381732173a3729671826197419731a6218621762132a098409140)) = box27686_1_gram610_run32 := by decide +kernel

private theorem box27686_1_gram610_run : box27686_1_gram608_right.bind (run row27686Orientation.signs 54 0x862186b996b821a798b661a582a3a273827381732173a3729671826197419731a6218621762132a09840914084a721a7617587a375a390a380a3a2738273217380739143a3728261a03140318621762132a0a9402130321043a721a787a3a2738273a372a072a37143717031) = box27686_1_gram610_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x862186b996b821a798b661a582a3a273827381732173a3729671826197419731a6218621762132a09840914084a721a7617587a375a390a380a3a2738273217380739143a3728261a03140318621762132a0a9402130321043a721a787a3a2738273a372a072a37143717031 box27686_1_gram610_run0_eq (box27686_1_gram610_run32_eq)

def box27686_1_gram610 : Tree 12 := .close 54 0x862186b996b821a798b661a582a3a273827381732173a3729671826197419731a6218621762132a09840914084a721a7617587a375a390a380a3a2738273217380739143a3728261a03140318621762132a0a9402130321043a721a787a3a2738273a372a072a37143717031
private theorem box27686_1_gram610_checked : box27686_1_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram608_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram610_run (by decide +kernel)

def box27686_1_gram608 : Tree 12 := .split 6 0x617587a175a1a471a0317621 3 7 (46291544848772) box27686_1_gram609 box27686_1_gram610
private theorem box27686_1_gram608_checked : box27686_1_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram607_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram608_run box27686_1_gram608_left_eq box27686_1_gram608_right_eq box27686_1_gram609_checked box27686_1_gram610_checked

private def box27686_1_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram607_right.bind (run row27686Orientation.signs 32 0x60a996b898b696a390a36371a651a0318621a3216321602196a0a940984021308210321084a721a7617587a375a380a3a2738273807387a1a471a371a651a0317621a321))).map Grid.toRows)
private def box27686_1_gram611_run0 : Option (Grid 12) := box27686_1_gram611_run0Rows.map Grid.ofRows
private theorem box27686_1_gram611_run0_eq : (box27686_1_gram607_right.bind (run row27686Orientation.signs 32 0x60a996b898b696a390a36371a651a0318621a3216321602196a0a940984021308210321084a721a7617587a375a380a3a2738273807387a1a471a371a651a0317621a321)) = box27686_1_gram611_run0 := by decide +kernel

private def box27686_1_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram611_run0.bind (run row27686Orientation.signs 2 0x60a996b8))).map Grid.toRows)
private def box27686_1_gram611_run32 : Option (Grid 12) := box27686_1_gram611_run32Rows.map Grid.ofRows
private theorem box27686_1_gram611_run32_eq : (box27686_1_gram611_run0.bind (run row27686Orientation.signs 2 0x60a996b8)) = box27686_1_gram611_run32 := by decide +kernel

private theorem box27686_1_gram611_run : box27686_1_gram607_right.bind (run row27686Orientation.signs 34 0x60a996b898b696a390a36371a651a0318621a3216321602196a0a940984021308210321084a721a7617587a375a380a3a2738273807387a1a471a371a651a0317621a321) = box27686_1_gram611_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x60a996b898b696a390a36371a651a0318621a3216321602196a0a940984021308210321084a721a7617587a375a380a3a2738273807387a1a471a371a651a0317621a321 box27686_1_gram611_run0_eq (box27686_1_gram611_run32_eq)

def box27686_1_gram611 : Tree 12 := .close 34 0x60a996b898b696a390a36371a651a0318621a3216321602196a0a940984021308210321084a721a7617587a375a380a3a2738273807387a1a471a371a651a0317621a321
private theorem box27686_1_gram611_checked : box27686_1_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram607_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram611_run (by decide +kernel)

def box27686_1_gram607 : Tree 12 := .split 31 0x76a26052a62121a761a5a27352735041a6212130321061a550314031a6212130321021a761a5a675a17575a3a273a653a07263525471a371537170313210 1 10 (170653384899873) box27686_1_gram608 box27686_1_gram611
private theorem box27686_1_gram607_checked : box27686_1_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram606_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram607_run box27686_1_gram607_left_eq box27686_1_gram607_right_eq box27686_1_gram608_checked box27686_1_gram611_checked

private def box27686_1_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram606_right.bind (run row27686Orientation.signs 13 0xa372a3212130321021a7a273a372a3212130321021a7a273a371))).map Grid.toRows)
private def box27686_1_gram612_run0 : Option (Grid 12) := box27686_1_gram612_run0Rows.map Grid.ofRows
private theorem box27686_1_gram612_run0_eq : (box27686_1_gram606_right.bind (run row27686Orientation.signs 13 0xa372a3212130321021a7a273a372a3212130321021a7a273a371)) = box27686_1_gram612_run0 := by decide +kernel

private theorem box27686_1_gram612_run : box27686_1_gram606_right.bind (run row27686Orientation.signs 13 0xa372a3212130321021a7a273a372a3212130321021a7a273a371) = box27686_1_gram612_run0 :=
  box27686_1_gram612_run0_eq

def box27686_1_gram612 : Tree 12 := .close 13 0xa372a3212130321021a7a273a372a3212130321021a7a273a371
private theorem box27686_1_gram612_checked : box27686_1_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram606_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram612_run (by decide +kernel)

def box27686_1_gram606 : Tree 12 := .split 50 0x21a7a27352732130321021a7a2732130321021a7a273321021a7a2732130321021a775a3a273a37153712130321043a721a771a575a3a2736372a37153712130321021a771a575a3a27376a2a471a37153712130321071a575a3a2732173a37121303210 1 7 (-41102347423815) box27686_1_gram607 box27686_1_gram612
private theorem box27686_1_gram606_checked : box27686_1_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram602_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram606_run box27686_1_gram606_left_eq box27686_1_gram606_right_eq box27686_1_gram607_checked box27686_1_gram612_checked

def box27686_1_gram602 : Tree 12 := .split 16 0x2130321075a32173321021739230213032102173213032102173a351a9312130 3 7 (34148023756720) box27686_1_gram603 box27686_1_gram606
theorem box27686_1_gram602_checked : box27686_1_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram574_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram602_run box27686_1_gram602_left_eq box27686_1_gram602_right_eq box27686_1_gram603_checked box27686_1_gram606_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
