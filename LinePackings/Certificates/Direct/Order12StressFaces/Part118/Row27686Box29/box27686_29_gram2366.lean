module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2350_right.bind (run row27686Orientation.signs 5 0x61a5a621a27354a1a371))).map Grid.toRows)
private def box27686_29_gram2366_run0 : Option (Grid 12) := box27686_29_gram2366_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2366_run0_eq : (box27686_29_gram2350_right.bind (run row27686Orientation.signs 5 0x61a5a621a27354a1a371)) = box27686_29_gram2366_run0 := by decide +kernel

private theorem box27686_29_gram2366_run : box27686_29_gram2350_right.bind (run row27686Orientation.signs 5 0x61a5a621a27354a1a371) = box27686_29_gram2366_run0 :=
  box27686_29_gram2366_run0_eq

private def box27686_29_gram2366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2366_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2366_left : Option (Grid 12) := box27686_29_gram2366_leftRows.map Grid.ofRows
private theorem box27686_29_gram2366_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2366_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2366_left := by decide +kernel

private def box27686_29_gram2366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2366_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2366_right : Option (Grid 12) := box27686_29_gram2366_rightRows.map Grid.ofRows
private theorem box27686_29_gram2366_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2366_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2366_right := by decide +kernel

private def box27686_29_gram2367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2366_left.bind (run row27686Orientation.signs 6 0x64a59574547143a775a1a471))).map Grid.toRows)
private def box27686_29_gram2367_run0 : Option (Grid 12) := box27686_29_gram2367_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2367_run0_eq : (box27686_29_gram2366_left.bind (run row27686Orientation.signs 6 0x64a59574547143a775a1a471)) = box27686_29_gram2367_run0 := by decide +kernel

private theorem box27686_29_gram2367_run : box27686_29_gram2366_left.bind (run row27686Orientation.signs 6 0x64a59574547143a775a1a471) = box27686_29_gram2367_run0 :=
  box27686_29_gram2367_run0_eq

private def box27686_29_gram2367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2367_run0 0 0 3 7 (27254938469181) false).map Grid.toRows)
private def box27686_29_gram2367_left : Option (Grid 12) := box27686_29_gram2367_leftRows.map Grid.ofRows
private theorem box27686_29_gram2367_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2367_run0 0 0 3 7 (27254938469181) false = box27686_29_gram2367_left := by decide +kernel

private def box27686_29_gram2367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2367_run0 0 0 3 7 (27254938469181) true).map Grid.toRows)
private def box27686_29_gram2367_right : Option (Grid 12) := box27686_29_gram2367_rightRows.map Grid.ofRows
private theorem box27686_29_gram2367_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2367_run0 0 0 3 7 (27254938469181) true = box27686_29_gram2367_right := by decide +kernel

private def box27686_29_gram2368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2367_left.bind (run row27686Orientation.signs 32 0x2130321061a5a273827321735031a6212130321053716450a94021303210a97475a32173a073507391436052503140312130321087a3527321737032a371537143717031))).map Grid.toRows)
private def box27686_29_gram2368_run0 : Option (Grid 12) := box27686_29_gram2368_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2368_run0_eq : (box27686_29_gram2367_left.bind (run row27686Orientation.signs 32 0x2130321061a5a273827321735031a6212130321053716450a94021303210a97475a32173a073507391436052503140312130321087a3527321737032a371537143717031)) = box27686_29_gram2368_run0 := by decide +kernel

private def box27686_29_gram2368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2368_run0.bind (run row27686Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box27686_29_gram2368_run32 : Option (Grid 12) := box27686_29_gram2368_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2368_run32_eq : (box27686_29_gram2368_run0.bind (run row27686Orientation.signs 2 0x21303210)) = box27686_29_gram2368_run32 := by decide +kernel

private theorem box27686_29_gram2368_run : box27686_29_gram2367_left.bind (run row27686Orientation.signs 34 0x2130321061a5a273827321735031a6212130321053716450a94021303210a97475a32173a073507391436052503140312130321087a3527321737032a371537143717031) = box27686_29_gram2368_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x2130321061a5a273827321735031a6212130321053716450a94021303210a97475a32173a073507391436052503140312130321087a3527321737032a371537143717031 box27686_29_gram2368_run0_eq (box27686_29_gram2368_run32_eq)

private def box27686_29_gram2368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2368_run32 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2368_left : Option (Grid 12) := box27686_29_gram2368_leftRows.map Grid.ofRows
private theorem box27686_29_gram2368_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2368_run32 0 0 1 10 (136203488554297) false = box27686_29_gram2368_left := by decide +kernel

private def box27686_29_gram2368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2368_run32 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2368_right : Option (Grid 12) := box27686_29_gram2368_rightRows.map Grid.ofRows
private theorem box27686_29_gram2368_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2368_run32 0 0 1 10 (136203488554297) true = box27686_29_gram2368_right := by decide +kernel

private def box27686_29_gram2369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2368_left.bind (run row27686Orientation.signs 22 0x61a587a1a6218621a940914061a590a385738173914387a153714031a621a94043a761a575a182a1a471a621))).map Grid.toRows)
private def box27686_29_gram2369_run0 : Option (Grid 12) := box27686_29_gram2369_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2369_run0_eq : (box27686_29_gram2368_left.bind (run row27686Orientation.signs 22 0x61a587a1a6218621a940914061a590a385738173914387a153714031a621a94043a761a575a182a1a471a621)) = box27686_29_gram2369_run0 := by decide +kernel

private theorem box27686_29_gram2369_run : box27686_29_gram2368_left.bind (run row27686Orientation.signs 22 0x61a587a1a6218621a940914061a590a385738173914387a153714031a621a94043a761a575a182a1a471a621) = box27686_29_gram2369_run0 :=
  box27686_29_gram2369_run0_eq

private def box27686_29_gram2369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2369_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2369_left : Option (Grid 12) := box27686_29_gram2369_leftRows.map Grid.ofRows
private theorem box27686_29_gram2369_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2369_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2369_left := by decide +kernel

private def box27686_29_gram2369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2369_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2369_right : Option (Grid 12) := box27686_29_gram2369_rightRows.map Grid.ofRows
private theorem box27686_29_gram2369_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2369_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2369_right := by decide +kernel

private def box27686_29_gram2370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2369_left.bind (run row27686Orientation.signs 32 0x63a996b898b66352967153719731a62186217621a94098409140321086b984a798b661a587a390a380a3527381732173a073807398539543914375a196719571a4715471a3715371437197317031a6217621))).map Grid.toRows)
private def box27686_29_gram2370_run0 : Option (Grid 12) := box27686_29_gram2370_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2370_run0_eq : (box27686_29_gram2369_left.bind (run row27686Orientation.signs 32 0x63a996b898b66352967153719731a62186217621a94098409140321086b984a798b661a587a390a380a3527381732173a073807398539543914375a196719571a4715471a3715371437197317031a6217621)) = box27686_29_gram2370_run0 := by decide +kernel

private def box27686_29_gram2370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2370_run0.bind (run row27686Orientation.signs 9 0x63a996b898b66352967153719731a6218621))).map Grid.toRows)
private def box27686_29_gram2370_run32 : Option (Grid 12) := box27686_29_gram2370_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2370_run32_eq : (box27686_29_gram2370_run0.bind (run row27686Orientation.signs 9 0x63a996b898b66352967153719731a6218621)) = box27686_29_gram2370_run32 := by decide +kernel

private theorem box27686_29_gram2370_run : box27686_29_gram2369_left.bind (run row27686Orientation.signs 41 0x63a996b898b66352967153719731a62186217621a94098409140321086b984a798b661a587a390a380a3527381732173a073807398539543914375a196719571a4715471a3715371437197317031a6217621) = box27686_29_gram2370_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63a996b898b66352967153719731a62186217621a94098409140321086b984a798b661a587a390a380a3527381732173a073807398539543914375a196719571a4715471a3715371437197317031a6217621 box27686_29_gram2370_run0_eq (box27686_29_gram2370_run32_eq)

def box27686_29_gram2370 : Tree 12 := .close 41 0x63a996b898b66352967153719731a62186217621a94098409140321086b984a798b661a587a390a380a3527381732173a073807398539543914375a196719571a4715471a3715371437197317031a6217621
private theorem box27686_29_gram2370_checked : box27686_29_gram2370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2369_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2370_run (by decide +kernel)

private def box27686_29_gram2371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2369_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6617575a390a3985395436052967154715371973150314031862176212130321086b998b66175a97485738273527381732173a07398539543914375a154a196719571a471a37153714371973170317621))).map Grid.toRows)
private def box27686_29_gram2371_run0 : Option (Grid 12) := box27686_29_gram2371_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2371_run0_eq : (box27686_29_gram2369_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6617575a390a3985395436052967154715371973150314031862176212130321086b998b66175a97485738273527381732173a07398539543914375a154a196719571a471a37153714371973170317621)) = box27686_29_gram2371_run0 := by decide +kernel

private def box27686_29_gram2371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2371_run0.bind (run row27686Orientation.signs 14 0x6431649063b996b8b39898b6617575a390a398539543605296715471))).map Grid.toRows)
private def box27686_29_gram2371_run32 : Option (Grid 12) := box27686_29_gram2371_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2371_run32_eq : (box27686_29_gram2371_run0.bind (run row27686Orientation.signs 14 0x6431649063b996b8b39898b6617575a390a398539543605296715471)) = box27686_29_gram2371_run32 := by decide +kernel

private theorem box27686_29_gram2371_run : box27686_29_gram2369_right.bind (run row27686Orientation.signs 46 0x6431649063b996b8b39898b6617575a390a3985395436052967154715371973150314031862176212130321086b998b66175a97485738273527381732173a07398539543914375a154a196719571a471a37153714371973170317621) = box27686_29_gram2371_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x6431649063b996b8b39898b6617575a390a3985395436052967154715371973150314031862176212130321086b998b66175a97485738273527381732173a07398539543914375a154a196719571a471a37153714371973170317621 box27686_29_gram2371_run0_eq (box27686_29_gram2371_run32_eq)

def box27686_29_gram2371 : Tree 12 := .close 46 0x6431649063b996b8b39898b6617575a390a3985395436052967154715371973150314031862176212130321086b998b66175a97485738273527381732173a07398539543914375a154a196719571a471a37153714371973170317621
private theorem box27686_29_gram2371_checked : box27686_29_gram2371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2369_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2371_run (by decide +kernel)

def box27686_29_gram2369 : Tree 12 := .split 22 0x61a587a1a6218621a940914061a590a385738173914387a153714031a621a94043a761a575a182a1a471a621 1 7 (-45873244227345) box27686_29_gram2370 box27686_29_gram2371
private theorem box27686_29_gram2369_checked : box27686_29_gram2369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2368_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2369_run box27686_29_gram2369_left_eq box27686_29_gram2369_right_eq box27686_29_gram2370_checked box27686_29_gram2371_checked

private def box27686_29_gram2372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2368_right.bind (run row27686Orientation.signs 32 0xa165a6736173763263b996b8b39898b68621964086b998b661a5647590a39853605276325031a621862176216490a940964086b998b661a5647575a390a385735273817398539543607263526052763287a1967154716371537197315031a621862176216490a940914061a575a390a3857382735273817397539543914360726352605287a196716471547153719731a0314031a6217621a9409540914043a761a587a375a390a3a27352738173a07387a175a182a1a471a371a031a621))).map Grid.toRows)
private def box27686_29_gram2372_run0 : Option (Grid 12) := box27686_29_gram2372_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2372_run0_eq : (box27686_29_gram2368_right.bind (run row27686Orientation.signs 32 0xa165a6736173763263b996b8b39898b68621964086b998b661a5647590a39853605276325031a621862176216490a940964086b998b661a5647575a390a385735273817398539543607263526052763287a1967154716371537197315031a621862176216490a940914061a575a390a3857382735273817397539543914360726352605287a196716471547153719731a0314031a6217621a9409540914043a761a587a375a390a3a27352738173a07387a175a182a1a471a371a031a621)) = box27686_29_gram2372_run0 := by decide +kernel

private def box27686_29_gram2372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2372_run0.bind (run row27686Orientation.signs 32 0xa165a6736173763263b996b8b39898b68621964086b998b661a5647590a39853605276325031a621862176216490a940964086b998b661a5647575a390a385735273817398539543607263526052763287a1967154716371537197315031a621862176216490a940914061a575a390a38573827352738173975395439143))).map Grid.toRows)
private def box27686_29_gram2372_run32 : Option (Grid 12) := box27686_29_gram2372_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2372_run32_eq : (box27686_29_gram2372_run0.bind (run row27686Orientation.signs 32 0xa165a6736173763263b996b8b39898b68621964086b998b661a5647590a39853605276325031a621862176216490a940964086b998b661a5647575a390a385735273817398539543607263526052763287a1967154716371537197315031a621862176216490a940914061a575a390a38573827352738173975395439143)) = box27686_29_gram2372_run32 := by decide +kernel

private def box27686_29_gram2372_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2372_run32.bind (run row27686Orientation.signs 31 0xa165a6736173763263b996b8b39898b68621964086b998b661a5647590a39853605276325031a621862176216490a940964086b998b661a5647575a390a3))).map Grid.toRows)
private def box27686_29_gram2372_run64 : Option (Grid 12) := box27686_29_gram2372_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2372_run64_eq : (box27686_29_gram2372_run32.bind (run row27686Orientation.signs 31 0xa165a6736173763263b996b8b39898b68621964086b998b661a5647590a39853605276325031a621862176216490a940964086b998b661a5647575a390a3)) = box27686_29_gram2372_run64 := by decide +kernel

private theorem box27686_29_gram2372_run : box27686_29_gram2368_right.bind (run row27686Orientation.signs 95 0xa165a6736173763263b996b8b39898b68621964086b998b661a5647590a39853605276325031a621862176216490a940964086b998b661a5647575a390a385735273817398539543607263526052763287a1967154716371537197315031a621862176216490a940914061a575a390a3857382735273817397539543914360726352605287a196716471547153719731a0314031a6217621a9409540914043a761a587a375a390a3a27352738173a07387a175a182a1a471a371a031a621) = box27686_29_gram2372_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0xa165a6736173763263b996b8b39898b68621964086b998b661a5647590a39853605276325031a621862176216490a940964086b998b661a5647575a390a385735273817398539543607263526052763287a1967154716371537197315031a621862176216490a940914061a575a390a3857382735273817397539543914360726352605287a196716471547153719731a0314031a6217621a9409540914043a761a587a375a390a3a27352738173a07387a175a182a1a471a371a031a621 box27686_29_gram2372_run0_eq (run_from_eq row27686Orientation.signs 32 31 0xa165a6736173763263b996b8b39898b68621964086b998b661a5647590a39853605276325031a621862176216490a940964086b998b661a5647575a390a385735273817398539543607263526052763287a1967154716371537197315031a621862176216490a940914061a575a390a38573827352738173975395439143 box27686_29_gram2372_run32_eq (box27686_29_gram2372_run64_eq))

def box27686_29_gram2372 : Tree 12 := .close 95 0xa165a6736173763263b996b8b39898b68621964086b998b661a5647590a39853605276325031a621862176216490a940964086b998b661a5647575a390a385735273817398539543607263526052763287a1967154716371537197315031a621862176216490a940914061a575a390a3857382735273817397539543914360726352605287a196716471547153719731a0314031a6217621a9409540914043a761a587a375a390a3a27352738173a07387a175a182a1a471a371a031a621
private theorem box27686_29_gram2372_checked : box27686_29_gram2372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2368_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2372_run (by decide +kernel)

def box27686_29_gram2368 : Tree 12 := .split 34 0x2130321061a5a273827321735031a6212130321053716450a94021303210a97475a32173a073507391436052503140312130321087a3527321737032a371537143717031 1 10 (136203488554297) box27686_29_gram2369 box27686_29_gram2372
private theorem box27686_29_gram2368_checked : box27686_29_gram2368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2367_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2368_run box27686_29_gram2368_left_eq box27686_29_gram2368_right_eq box27686_29_gram2369_checked box27686_29_gram2372_checked

private def box27686_29_gram2373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2367_right.bind (run row27686Orientation.signs 7 0x2130321021732130321021734371))).map Grid.toRows)
private def box27686_29_gram2373_run0 : Option (Grid 12) := box27686_29_gram2373_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2373_run0_eq : (box27686_29_gram2367_right.bind (run row27686Orientation.signs 7 0x2130321021732130321021734371)) = box27686_29_gram2373_run0 := by decide +kernel

private theorem box27686_29_gram2373_run : box27686_29_gram2367_right.bind (run row27686Orientation.signs 7 0x2130321021732130321021734371) = box27686_29_gram2373_run0 :=
  box27686_29_gram2373_run0_eq

private def box27686_29_gram2373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2373_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2373_left : Option (Grid 12) := box27686_29_gram2373_leftRows.map Grid.ofRows
private theorem box27686_29_gram2373_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2373_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2373_left := by decide +kernel

private def box27686_29_gram2373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2373_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2373_right : Option (Grid 12) := box27686_29_gram2373_rightRows.map Grid.ofRows
private theorem box27686_29_gram2373_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2373_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2373_right := by decide +kernel

private def box27686_29_gram2374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2373_left.bind (run row27686Orientation.signs 9 0x61a582734031a62161a587a3a273a371a621))).map Grid.toRows)
private def box27686_29_gram2374_run0 : Option (Grid 12) := box27686_29_gram2374_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2374_run0_eq : (box27686_29_gram2373_left.bind (run row27686Orientation.signs 9 0x61a582734031a62161a587a3a273a371a621)) = box27686_29_gram2374_run0 := by decide +kernel

private theorem box27686_29_gram2374_run : box27686_29_gram2373_left.bind (run row27686Orientation.signs 9 0x61a582734031a62161a587a3a273a371a621) = box27686_29_gram2374_run0 :=
  box27686_29_gram2374_run0_eq

private def box27686_29_gram2374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2374_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2374_left : Option (Grid 12) := box27686_29_gram2374_leftRows.map Grid.ofRows
private theorem box27686_29_gram2374_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2374_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2374_left := by decide +kernel

private def box27686_29_gram2374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2374_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2374_right : Option (Grid 12) := box27686_29_gram2374_rightRows.map Grid.ofRows
private theorem box27686_29_gram2374_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2374_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2374_right := by decide +kernel

private def box27686_29_gram2375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2374_left.bind (run row27686Orientation.signs 31 0x63a996b898b686a585a398738573635287a1967153719731a6217621a940984084a787a380a3a27352732173a0739143904375a1a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram2375_run0 : Option (Grid 12) := box27686_29_gram2375_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2375_run0_eq : (box27686_29_gram2374_left.bind (run row27686Orientation.signs 31 0x63a996b898b686a585a398738573635287a1967153719731a6217621a940984084a787a380a3a27352732173a0739143904375a1a471a371537143717031)) = box27686_29_gram2375_run0 := by decide +kernel

private theorem box27686_29_gram2375_run : box27686_29_gram2374_left.bind (run row27686Orientation.signs 31 0x63a996b898b686a585a398738573635287a1967153719731a6217621a940984084a787a380a3a27352732173a0739143904375a1a471a371537143717031) = box27686_29_gram2375_run0 :=
  box27686_29_gram2375_run0_eq

def box27686_29_gram2375 : Tree 12 := .close 31 0x63a996b898b686a585a398738573635287a1967153719731a6217621a940984084a787a380a3a27352732173a0739143904375a1a471a371537143717031
private theorem box27686_29_gram2375_checked : box27686_29_gram2375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2374_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2375_run (by decide +kernel)

private def box27686_29_gram2376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2374_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1766175b794b19398a2b7929671826197318621762192a0a940914086b998b6b29661a56175b38475a392a390a382738173217398539543b16287a182a196715471537197314031a62186217621a9402130321084a76175957487a38573a27381732173a07397539543914387a175a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_29_gram2376_run0 : Option (Grid 12) := box27686_29_gram2376_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2376_run0_eq : (box27686_29_gram2374_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1766175b794b19398a2b7929671826197318621762192a0a940914086b998b6b29661a56175b38475a392a390a382738173217398539543b16287a182a196715471537197314031a62186217621a9402130321084a76175957487a38573a27381732173a07397539543914387a175a1a471a3715371437170317621)) = box27686_29_gram2376_run0 := by decide +kernel

private def box27686_29_gram2376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2376_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1766175b794b19398a2b7929671826197318621762192a0a940914086b998b6b29661a56175b38475a392a390a382738173217398539543b16287a1))).map Grid.toRows)
private def box27686_29_gram2376_run32 : Option (Grid 12) := box27686_29_gram2376_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2376_run32_eq : (box27686_29_gram2376_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1766175b794b19398a2b7929671826197318621762192a0a940914086b998b6b29661a56175b38475a392a390a382738173217398539543b16287a1)) = box27686_29_gram2376_run32 := by decide +kernel

private def box27686_29_gram2376_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2376_run32.bind (run row27686Orientation.signs 1 0x61b8))).map Grid.toRows)
private def box27686_29_gram2376_run64 : Option (Grid 12) := box27686_29_gram2376_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2376_run64_eq : (box27686_29_gram2376_run32.bind (run row27686Orientation.signs 1 0x61b8)) = box27686_29_gram2376_run64 := by decide +kernel

private theorem box27686_29_gram2376_run : box27686_29_gram2374_right.bind (run row27686Orientation.signs 65 0x61b8b19898b6b1766175b794b19398a2b7929671826197318621762192a0a940914086b998b6b29661a56175b38475a392a390a382738173217398539543b16287a182a196715471537197314031a62186217621a9402130321084a76175957487a38573a27381732173a07397539543914387a175a1a471a3715371437170317621) = box27686_29_gram2376_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x61b8b19898b6b1766175b794b19398a2b7929671826197318621762192a0a940914086b998b6b29661a56175b38475a392a390a382738173217398539543b16287a182a196715471537197314031a62186217621a9402130321084a76175957487a38573a27381732173a07397539543914387a175a1a471a3715371437170317621 box27686_29_gram2376_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x61b8b19898b6b1766175b794b19398a2b7929671826197318621762192a0a940914086b998b6b29661a56175b38475a392a390a382738173217398539543b16287a1 box27686_29_gram2376_run32_eq (box27686_29_gram2376_run64_eq))

def box27686_29_gram2376 : Tree 12 := .close 65 0x61b8b19898b6b1766175b794b19398a2b7929671826197318621762192a0a940914086b998b6b29661a56175b38475a392a390a382738173217398539543b16287a182a196715471537197314031a62186217621a9402130321084a76175957487a38573a27381732173a07397539543914387a175a1a471a3715371437170317621
private theorem box27686_29_gram2376_checked : box27686_29_gram2376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2374_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2376_run (by decide +kernel)

def box27686_29_gram2374 : Tree 12 := .split 9 0x61a582734031a62161a587a3a273a371a621 1 7 (-45873244227345) box27686_29_gram2375 box27686_29_gram2376
private theorem box27686_29_gram2374_checked : box27686_29_gram2374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2373_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2374_run box27686_29_gram2374_left_eq box27686_29_gram2374_right_eq box27686_29_gram2375_checked box27686_29_gram2376_checked

private def box27686_29_gram2377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2373_right.bind (run row27686Orientation.signs 30 0xb384914084a790a387a18621a9408573817387a161a582738173914387a164a15371a0314031a62143a761a587a3a273a07375a182a1a471a371a621))).map Grid.toRows)
private def box27686_29_gram2377_run0 : Option (Grid 12) := box27686_29_gram2377_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2377_run0_eq : (box27686_29_gram2373_right.bind (run row27686Orientation.signs 30 0xb384914084a790a387a18621a9408573817387a161a582738173914387a164a15371a0314031a62143a761a587a3a273a07375a182a1a471a371a621)) = box27686_29_gram2377_run0 := by decide +kernel

private theorem box27686_29_gram2377_run : box27686_29_gram2373_right.bind (run row27686Orientation.signs 30 0xb384914084a790a387a18621a9408573817387a161a582738173914387a164a15371a0314031a62143a761a587a3a273a07375a182a1a471a371a621) = box27686_29_gram2377_run0 :=
  box27686_29_gram2377_run0_eq

private def box27686_29_gram2377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2377_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2377_left : Option (Grid 12) := box27686_29_gram2377_leftRows.map Grid.ofRows
private theorem box27686_29_gram2377_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2377_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2377_left := by decide +kernel

private def box27686_29_gram2377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2377_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2377_right : Option (Grid 12) := box27686_29_gram2377_rightRows.map Grid.ofRows
private theorem box27686_29_gram2377_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2377_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2377_right := by decide +kernel

private def box27686_29_gram2378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2377_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a590a3a073607260529671a0517051973150314031a62186217621a9409840914086b984a798b687a3a273527381732173a07380735073985395439143904375a196719571a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_29_gram2378_run0 : Option (Grid 12) := box27686_29_gram2378_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2378_run0_eq : (box27686_29_gram2377_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a590a3a073607260529671a0517051973150314031a62186217621a9409840914086b984a798b687a3a273527381732173a07380735073985395439143904375a196719571a4715471a37153714371973170317621)) = box27686_29_gram2378_run0 := by decide +kernel

private def box27686_29_gram2378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2378_run0.bind (run row27686Orientation.signs 17 0x6431649063b996b8b39898b661a590a3a073607260529671a0517051973150314031))).map Grid.toRows)
private def box27686_29_gram2378_run32 : Option (Grid 12) := box27686_29_gram2378_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2378_run32_eq : (box27686_29_gram2378_run0.bind (run row27686Orientation.signs 17 0x6431649063b996b8b39898b661a590a3a073607260529671a0517051973150314031)) = box27686_29_gram2378_run32 := by decide +kernel

private theorem box27686_29_gram2378_run : box27686_29_gram2377_left.bind (run row27686Orientation.signs 49 0x6431649063b996b8b39898b661a590a3a073607260529671a0517051973150314031a62186217621a9409840914086b984a798b687a3a273527381732173a07380735073985395439143904375a196719571a4715471a37153714371973170317621) = box27686_29_gram2378_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x6431649063b996b8b39898b661a590a3a073607260529671a0517051973150314031a62186217621a9409840914086b984a798b687a3a273527381732173a07380735073985395439143904375a196719571a4715471a37153714371973170317621 box27686_29_gram2378_run0_eq (box27686_29_gram2378_run32_eq)

def box27686_29_gram2378 : Tree 12 := .close 49 0x6431649063b996b8b39898b661a590a3a073607260529671a0517051973150314031a62186217621a9409840914086b984a798b687a3a273527381732173a07380735073985395439143904375a196719571a4715471a37153714371973170317621
private theorem box27686_29_gram2378_checked : box27686_29_gram2378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2377_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2378_run (by decide +kernel)

private def box27686_29_gram2379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2377_right.bind (run row27686Orientation.signs 32 0x86b484a28432647142718261423186217621b4906490321086b996b898b664756175b06575a390a3b083b573a27382738173217380735073985395436072605287a182a1b7819671547153719731503140318621762132a0a9402130321086b998b66175b794b38487a375a384a390a3b1938573a273527381732173a073507398539543914387a175a154a196719571a471a37153714371973170317621))).map Grid.toRows)
private def box27686_29_gram2379_run0 : Option (Grid 12) := box27686_29_gram2379_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2379_run0_eq : (box27686_29_gram2377_right.bind (run row27686Orientation.signs 32 0x86b484a28432647142718261423186217621b4906490321086b996b898b664756175b06575a390a3b083b573a27382738173217380735073985395436072605287a182a1b7819671547153719731503140318621762132a0a9402130321086b998b66175b794b38487a375a384a390a3b1938573a273527381732173a073507398539543914387a175a154a196719571a471a37153714371973170317621)) = box27686_29_gram2379_run0 := by decide +kernel

private def box27686_29_gram2379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2379_run0.bind (run row27686Orientation.signs 32 0x86b484a28432647142718261423186217621b4906490321086b996b898b664756175b06575a390a3b083b573a27382738173217380735073985395436072605287a182a1b7819671547153719731503140318621762132a0a94021303210))).map Grid.toRows)
private def box27686_29_gram2379_run32 : Option (Grid 12) := box27686_29_gram2379_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2379_run32_eq : (box27686_29_gram2379_run0.bind (run row27686Orientation.signs 32 0x86b484a28432647142718261423186217621b4906490321086b996b898b664756175b06575a390a3b083b573a27382738173217380735073985395436072605287a182a1b7819671547153719731503140318621762132a0a94021303210)) = box27686_29_gram2379_run32 := by decide +kernel

private def box27686_29_gram2379_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2379_run32.bind (run row27686Orientation.signs 15 0x86b484a28432647142718261423186217621b4906490321086b996b898b6))).map Grid.toRows)
private def box27686_29_gram2379_run64 : Option (Grid 12) := box27686_29_gram2379_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2379_run64_eq : (box27686_29_gram2379_run32.bind (run row27686Orientation.signs 15 0x86b484a28432647142718261423186217621b4906490321086b996b898b6)) = box27686_29_gram2379_run64 := by decide +kernel

private theorem box27686_29_gram2379_run : box27686_29_gram2377_right.bind (run row27686Orientation.signs 79 0x86b484a28432647142718261423186217621b4906490321086b996b898b664756175b06575a390a3b083b573a27382738173217380735073985395436072605287a182a1b7819671547153719731503140318621762132a0a9402130321086b998b66175b794b38487a375a384a390a3b1938573a273527381732173a073507398539543914387a175a154a196719571a471a37153714371973170317621) = box27686_29_gram2379_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x86b484a28432647142718261423186217621b4906490321086b996b898b664756175b06575a390a3b083b573a27382738173217380735073985395436072605287a182a1b7819671547153719731503140318621762132a0a9402130321086b998b66175b794b38487a375a384a390a3b1938573a273527381732173a073507398539543914387a175a154a196719571a471a37153714371973170317621 box27686_29_gram2379_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x86b484a28432647142718261423186217621b4906490321086b996b898b664756175b06575a390a3b083b573a27382738173217380735073985395436072605287a182a1b7819671547153719731503140318621762132a0a94021303210 box27686_29_gram2379_run32_eq (box27686_29_gram2379_run64_eq))

def box27686_29_gram2379 : Tree 12 := .close 79 0x86b484a28432647142718261423186217621b4906490321086b996b898b664756175b06575a390a3b083b573a27382738173217380735073985395436072605287a182a1b7819671547153719731503140318621762132a0a9402130321086b998b66175b794b38487a375a384a390a3b1938573a273527381732173a073507398539543914387a175a154a196719571a471a37153714371973170317621
private theorem box27686_29_gram2379_checked : box27686_29_gram2379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2377_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2379_run (by decide +kernel)

def box27686_29_gram2377 : Tree 12 := .split 30 0xb384914084a790a387a18621a9408573817387a161a582738173914387a164a15371a0314031a62143a761a587a3a273a07375a182a1a471a371a621 1 7 (-45873244227345) box27686_29_gram2378 box27686_29_gram2379
private theorem box27686_29_gram2377_checked : box27686_29_gram2377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2373_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2377_run box27686_29_gram2377_left_eq box27686_29_gram2377_right_eq box27686_29_gram2378_checked box27686_29_gram2379_checked

def box27686_29_gram2373 : Tree 12 := .split 7 0x2130321021732130321021734371 1 10 (136203488554297) box27686_29_gram2374 box27686_29_gram2377
private theorem box27686_29_gram2373_checked : box27686_29_gram2373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2367_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2373_run box27686_29_gram2373_left_eq box27686_29_gram2373_right_eq box27686_29_gram2374_checked box27686_29_gram2377_checked

def box27686_29_gram2367 : Tree 12 := .split 6 0x64a59574547143a775a1a471 3 7 (27254938469181) box27686_29_gram2368 box27686_29_gram2373
private theorem box27686_29_gram2367_checked : box27686_29_gram2367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2366_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2367_run box27686_29_gram2367_left_eq box27686_29_gram2367_right_eq box27686_29_gram2368_checked box27686_29_gram2373_checked

private def box27686_29_gram2380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2366_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b2838273b3719540b17661a5b79490a3b193b783b16297315031a62176215021a9409140213032106175b384957475a3217391435371a031403176212130321084a743a7617587a375a352732173a07387a175a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_29_gram2380_run0 : Option (Grid 12) := box27686_29_gram2380_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2380_run0_eq : (box27686_29_gram2366_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b2838273b3719540b17661a5b79490a3b193b783b16297315031a62176215021a9409140213032106175b384957475a3217391435371a031403176212130321084a743a7617587a375a352732173a07387a175a1a4715471a3715371437170317621)) = box27686_29_gram2380_run0 := by decide +kernel

private def box27686_29_gram2380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2380_run0.bind (run row27686Orientation.signs 21 0x21b6b265b593b193b2838273b3719540b17661a5b79490a3b193b783b16297315031a62176215021a940))).map Grid.toRows)
private def box27686_29_gram2380_run32 : Option (Grid 12) := box27686_29_gram2380_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2380_run32_eq : (box27686_29_gram2380_run0.bind (run row27686Orientation.signs 21 0x21b6b265b593b193b2838273b3719540b17661a5b79490a3b193b783b16297315031a62176215021a940)) = box27686_29_gram2380_run32 := by decide +kernel

private theorem box27686_29_gram2380_run : box27686_29_gram2366_right.bind (run row27686Orientation.signs 53 0x21b6b265b593b193b2838273b3719540b17661a5b79490a3b193b783b16297315031a62176215021a9409140213032106175b384957475a3217391435371a031403176212130321084a743a7617587a375a352732173a07387a175a1a4715471a3715371437170317621) = box27686_29_gram2380_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x21b6b265b593b193b2838273b3719540b17661a5b79490a3b193b783b16297315031a62176215021a9409140213032106175b384957475a3217391435371a031403176212130321084a743a7617587a375a352732173a07387a175a1a4715471a3715371437170317621 box27686_29_gram2380_run0_eq (box27686_29_gram2380_run32_eq)

def box27686_29_gram2380 : Tree 12 := .close 53 0x21b6b265b593b193b2838273b3719540b17661a5b79490a3b193b783b16297315031a62176215021a9409140213032106175b384957475a3217391435371a031403176212130321084a743a7617587a375a352732173a07387a175a1a4715471a3715371437170317621
private theorem box27686_29_gram2380_checked : box27686_29_gram2380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2366_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2380_run (by decide +kernel)

def box27686_29_gram2366 : Tree 12 := .split 5 0x61a5a621a27354a1a371 1 7 (-40357871039510) box27686_29_gram2367 box27686_29_gram2380
theorem box27686_29_gram2366_checked : box27686_29_gram2366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2350_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2366_run box27686_29_gram2366_left_eq box27686_29_gram2366_right_eq box27686_29_gram2367_checked box27686_29_gram2380_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
