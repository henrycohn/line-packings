module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram776_right.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173213032102173))).map Grid.toRows)
private def box27686_20_gram790_run0 : Option (Grid 12) := box27686_20_gram790_run0Rows.map Grid.ofRows
private theorem box27686_20_gram790_run0_eq : (box27686_20_gram776_right.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173213032102173)) = box27686_20_gram790_run0 := by decide +kernel

private theorem box27686_20_gram790_run : box27686_20_gram776_right.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173213032102173) = box27686_20_gram790_run0 :=
  box27686_20_gram790_run0_eq

private def box27686_20_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram790_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram790_left : Option (Grid 12) := box27686_20_gram790_leftRows.map Grid.ofRows
private theorem box27686_20_gram790_left_eq : splitChild? row27686Orientation.signs box27686_20_gram790_run0 0 0 1 10 (93128684350646) false = box27686_20_gram790_left := by decide +kernel

private def box27686_20_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram790_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram790_right : Option (Grid 12) := box27686_20_gram790_rightRows.map Grid.ofRows
private theorem box27686_20_gram790_right_eq : splitChild? row27686Orientation.signs box27686_20_gram790_run0 0 0 1 10 (93128684350646) true = box27686_20_gram790_right := by decide +kernel

private def box27686_20_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram790_left.bind (run row27686Orientation.signs 7 0x53718173637287a175a121303210))).map Grid.toRows)
private def box27686_20_gram791_run0 : Option (Grid 12) := box27686_20_gram791_run0Rows.map Grid.ofRows
private theorem box27686_20_gram791_run0_eq : (box27686_20_gram790_left.bind (run row27686Orientation.signs 7 0x53718173637287a175a121303210)) = box27686_20_gram791_run0 := by decide +kernel

private theorem box27686_20_gram791_run : box27686_20_gram790_left.bind (run row27686Orientation.signs 7 0x53718173637287a175a121303210) = box27686_20_gram791_run0 :=
  box27686_20_gram791_run0_eq

private def box27686_20_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram791_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
private def box27686_20_gram791_left : Option (Grid 12) := box27686_20_gram791_leftRows.map Grid.ofRows
private theorem box27686_20_gram791_left_eq : splitChild? row27686Orientation.signs box27686_20_gram791_run0 0 0 3 7 (29467159600769) false = box27686_20_gram791_left := by decide +kernel

private def box27686_20_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram791_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
private def box27686_20_gram791_right : Option (Grid 12) := box27686_20_gram791_rightRows.map Grid.ofRows
private theorem box27686_20_gram791_right_eq : splitChild? row27686Orientation.signs box27686_20_gram791_run0 0 0 3 7 (29467159600769) true = box27686_20_gram791_right := by decide +kernel

private def box27686_20_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram791_left.bind (run row27686Orientation.signs 32 0x21a52165a273527361735263a382763253718261638761876175a2737632713287a175a1a37121303210638781732173713287a1862176212130321061a581732173713287a1a621632121303210a2738273817321736152713287a121303210527381732173765387a1a3715371))).map Grid.toRows)
private def box27686_20_gram792_run0 : Option (Grid 12) := box27686_20_gram792_run0Rows.map Grid.ofRows
private theorem box27686_20_gram792_run0_eq : (box27686_20_gram791_left.bind (run row27686Orientation.signs 32 0x21a52165a273527361735263a382763253718261638761876175a2737632713287a175a1a37121303210638781732173713287a1862176212130321061a581732173713287a1a621632121303210a2738273817321736152713287a121303210527381732173765387a1a3715371)) = box27686_20_gram792_run0 := by decide +kernel

private def box27686_20_gram792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram792_run0.bind (run row27686Orientation.signs 23 0x21a52165a273527361735263a382763253718261638761876175a2737632713287a175a1a3712130321063878173))).map Grid.toRows)
private def box27686_20_gram792_run32 : Option (Grid 12) := box27686_20_gram792_run32Rows.map Grid.ofRows
private theorem box27686_20_gram792_run32_eq : (box27686_20_gram792_run0.bind (run row27686Orientation.signs 23 0x21a52165a273527361735263a382763253718261638761876175a2737632713287a175a1a3712130321063878173)) = box27686_20_gram792_run32 := by decide +kernel

private theorem box27686_20_gram792_run : box27686_20_gram791_left.bind (run row27686Orientation.signs 55 0x21a52165a273527361735263a382763253718261638761876175a2737632713287a175a1a37121303210638781732173713287a1862176212130321061a581732173713287a1a621632121303210a2738273817321736152713287a121303210527381732173765387a1a3715371) = box27686_20_gram792_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x21a52165a273527361735263a382763253718261638761876175a2737632713287a175a1a37121303210638781732173713287a1862176212130321061a581732173713287a1a621632121303210a2738273817321736152713287a121303210527381732173765387a1a3715371 box27686_20_gram792_run0_eq (box27686_20_gram792_run32_eq)

def box27686_20_gram792 : Tree 12 := .close 55 0x21a52165a273527361735263a382763253718261638761876175a2737632713287a175a1a37121303210638781732173713287a1862176212130321061a581732173713287a1a621632121303210a2738273817321736152713287a121303210527381732173765387a1a3715371
private theorem box27686_20_gram792_checked : box27686_20_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram791_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram792_run (by decide +kernel)

private def box27686_20_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram791_right.bind (run row27686Orientation.signs 11 0x84909830213032105273817321738073703287a18471))).map Grid.toRows)
private def box27686_20_gram793_run0 : Option (Grid 12) := box27686_20_gram793_run0Rows.map Grid.ofRows
private theorem box27686_20_gram793_run0_eq : (box27686_20_gram791_right.bind (run row27686Orientation.signs 11 0x84909830213032105273817321738073703287a18471)) = box27686_20_gram793_run0 := by decide +kernel

private theorem box27686_20_gram793_run : box27686_20_gram791_right.bind (run row27686Orientation.signs 11 0x84909830213032105273817321738073703287a18471) = box27686_20_gram793_run0 :=
  box27686_20_gram793_run0_eq

private def box27686_20_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram793_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram793_left : Option (Grid 12) := box27686_20_gram793_leftRows.map Grid.ofRows
private theorem box27686_20_gram793_left_eq : splitChild? row27686Orientation.signs box27686_20_gram793_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram793_left := by decide +kernel

private def box27686_20_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram793_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram793_right : Option (Grid 12) := box27686_20_gram793_rightRows.map Grid.ofRows
private theorem box27686_20_gram793_right_eq : splitChild? row27686Orientation.signs box27686_20_gram793_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram793_right := by decide +kernel

private def box27686_20_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram793_left.bind (run row27686Orientation.signs 32 0x409898b6967184719731403186217621981096b8987491748493978382738173807397539543615287a184a154715371437195418621984084a743a761a58273527381738073a6537653635287a175a1a4715471a37153717031))).map Grid.toRows)
private def box27686_20_gram794_run0 : Option (Grid 12) := box27686_20_gram794_run0Rows.map Grid.ofRows
private theorem box27686_20_gram794_run0_eq : (box27686_20_gram793_left.bind (run row27686Orientation.signs 32 0x409898b6967184719731403186217621981096b8987491748493978382738173807397539543615287a184a154715371437195418621984084a743a761a58273527381738073a6537653635287a175a1a4715471a37153717031)) = box27686_20_gram794_run0 := by decide +kernel

private def box27686_20_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram794_run0.bind (run row27686Orientation.signs 13 0x409898b6967184719731403186217621981096b8987491748493))).map Grid.toRows)
private def box27686_20_gram794_run32 : Option (Grid 12) := box27686_20_gram794_run32Rows.map Grid.ofRows
private theorem box27686_20_gram794_run32_eq : (box27686_20_gram794_run0.bind (run row27686Orientation.signs 13 0x409898b6967184719731403186217621981096b8987491748493)) = box27686_20_gram794_run32 := by decide +kernel

private theorem box27686_20_gram794_run : box27686_20_gram793_left.bind (run row27686Orientation.signs 45 0x409898b6967184719731403186217621981096b8987491748493978382738173807397539543615287a184a154715371437195418621984084a743a761a58273527381738073a6537653635287a175a1a4715471a37153717031) = box27686_20_gram794_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b6967184719731403186217621981096b8987491748493978382738173807397539543615287a184a154715371437195418621984084a743a761a58273527381738073a6537653635287a175a1a4715471a37153717031 box27686_20_gram794_run0_eq (box27686_20_gram794_run32_eq)

def box27686_20_gram794 : Tree 12 := .close 45 0x409898b6967184719731403186217621981096b8987491748493978382738173807397539543615287a184a154715371437195418621984084a743a761a58273527381738073a6537653635287a175a1a4715471a37153717031
private theorem box27686_20_gram794_checked : box27686_20_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram793_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram794_run (by decide +kernel)

private def box27686_20_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram793_right.bind (run row27686Orientation.signs 29 0x218661a582738173618287a1a621862121303210618761758273817387a1a27176212130321061a5a27381732173a6537653635287a175a1a371))).map Grid.toRows)
private def box27686_20_gram795_run0 : Option (Grid 12) := box27686_20_gram795_run0Rows.map Grid.ofRows
private theorem box27686_20_gram795_run0_eq : (box27686_20_gram793_right.bind (run row27686Orientation.signs 29 0x218661a582738173618287a1a621862121303210618761758273817387a1a27176212130321061a5a27381732173a6537653635287a175a1a371)) = box27686_20_gram795_run0 := by decide +kernel

private theorem box27686_20_gram795_run : box27686_20_gram793_right.bind (run row27686Orientation.signs 29 0x218661a582738173618287a1a621862121303210618761758273817387a1a27176212130321061a5a27381732173a6537653635287a175a1a371) = box27686_20_gram795_run0 :=
  box27686_20_gram795_run0_eq

def box27686_20_gram795 : Tree 12 := .close 29 0x218661a582738173618287a1a621862121303210618761758273817387a1a27176212130321061a5a27381732173a6537653635287a175a1a371
private theorem box27686_20_gram795_checked : box27686_20_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram793_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram795_run (by decide +kernel)

def box27686_20_gram793 : Tree 12 := .split 11 0x84909830213032105273817321738073703287a18471 1 7 (-35859546445317) box27686_20_gram794 box27686_20_gram795
private theorem box27686_20_gram793_checked : box27686_20_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram791_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram793_run box27686_20_gram793_left_eq box27686_20_gram793_right_eq box27686_20_gram794_checked box27686_20_gram795_checked

def box27686_20_gram791 : Tree 12 := .split 7 0x53718173637287a175a121303210 3 7 (29467159600769) box27686_20_gram792 box27686_20_gram793
private theorem box27686_20_gram791_checked : box27686_20_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram790_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram791_run box27686_20_gram791_left_eq box27686_20_gram791_right_eq box27686_20_gram792_checked box27686_20_gram793_checked

private def box27686_20_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram790_right.bind (run row27686Orientation.signs 11 0x615287a187a352737653637275a154a1a471a3713210))).map Grid.toRows)
private def box27686_20_gram796_run0 : Option (Grid 12) := box27686_20_gram796_run0Rows.map Grid.ofRows
private theorem box27686_20_gram796_run0_eq : (box27686_20_gram790_right.bind (run row27686Orientation.signs 11 0x615287a187a352737653637275a154a1a471a3713210)) = box27686_20_gram796_run0 := by decide +kernel

private theorem box27686_20_gram796_run : box27686_20_gram790_right.bind (run row27686Orientation.signs 11 0x615287a187a352737653637275a154a1a471a3713210) = box27686_20_gram796_run0 :=
  box27686_20_gram796_run0_eq

private def box27686_20_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram796_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
private def box27686_20_gram796_left : Option (Grid 12) := box27686_20_gram796_leftRows.map Grid.ofRows
private theorem box27686_20_gram796_left_eq : splitChild? row27686Orientation.signs box27686_20_gram796_run0 0 0 3 7 (29467159600769) false = box27686_20_gram796_left := by decide +kernel

private def box27686_20_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram796_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
private def box27686_20_gram796_right : Option (Grid 12) := box27686_20_gram796_rightRows.map Grid.ofRows
private theorem box27686_20_gram796_right_eq : splitChild? row27686Orientation.signs box27686_20_gram796_run0 0 0 3 7 (29467159600769) true = box27686_20_gram796_right := by decide +kernel

private def box27686_20_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram796_left.bind (run row27686Orientation.signs 32 0x8173763287a1a27382738173713287a1a37170314031762163212130321043a761a581732173713287a14371a6212130321061a5a27381732173713287a1a371a6212130321081737132703287a18173217387a121303210a2738173713287a1213032108173217387a1817387a18173713287a12130321061a581732173713287a1a62121303210a27381732173a371))).map Grid.toRows)
private def box27686_20_gram797_run0 : Option (Grid 12) := box27686_20_gram797_run0Rows.map Grid.ofRows
private theorem box27686_20_gram797_run0_eq : (box27686_20_gram796_left.bind (run row27686Orientation.signs 32 0x8173763287a1a27382738173713287a1a37170314031762163212130321043a761a581732173713287a14371a6212130321061a5a27381732173713287a1a371a6212130321081737132703287a18173217387a121303210a2738173713287a1213032108173217387a1817387a18173713287a12130321061a581732173713287a1a62121303210a27381732173a371)) = box27686_20_gram797_run0 := by decide +kernel

private def box27686_20_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram797_run0.bind (run row27686Orientation.signs 32 0x8173763287a1a27382738173713287a1a37170314031762163212130321043a761a581732173713287a14371a6212130321061a5a27381732173713287a1a371a6212130321081737132703287a18173))).map Grid.toRows)
private def box27686_20_gram797_run32 : Option (Grid 12) := box27686_20_gram797_run32Rows.map Grid.ofRows
private theorem box27686_20_gram797_run32_eq : (box27686_20_gram797_run0.bind (run row27686Orientation.signs 32 0x8173763287a1a27382738173713287a1a37170314031762163212130321043a761a581732173713287a14371a6212130321061a5a27381732173713287a1a371a6212130321081737132703287a18173)) = box27686_20_gram797_run32 := by decide +kernel

private def box27686_20_gram797_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram797_run32.bind (run row27686Orientation.signs 8 0x8173763287a1a27382738173713287a1))).map Grid.toRows)
private def box27686_20_gram797_run64 : Option (Grid 12) := box27686_20_gram797_run64Rows.map Grid.ofRows
private theorem box27686_20_gram797_run64_eq : (box27686_20_gram797_run32.bind (run row27686Orientation.signs 8 0x8173763287a1a27382738173713287a1)) = box27686_20_gram797_run64 := by decide +kernel

private theorem box27686_20_gram797_run : box27686_20_gram796_left.bind (run row27686Orientation.signs 72 0x8173763287a1a27382738173713287a1a37170314031762163212130321043a761a581732173713287a14371a6212130321061a5a27381732173713287a1a371a6212130321081737132703287a18173217387a121303210a2738173713287a1213032108173217387a1817387a18173713287a12130321061a581732173713287a1a62121303210a27381732173a371) = box27686_20_gram797_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x8173763287a1a27382738173713287a1a37170314031762163212130321043a761a581732173713287a14371a6212130321061a5a27381732173713287a1a371a6212130321081737132703287a18173217387a121303210a2738173713287a1213032108173217387a1817387a18173713287a12130321061a581732173713287a1a62121303210a27381732173a371 box27686_20_gram797_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x8173763287a1a27382738173713287a1a37170314031762163212130321043a761a581732173713287a14371a6212130321061a5a27381732173713287a1a371a6212130321081737132703287a18173 box27686_20_gram797_run32_eq (box27686_20_gram797_run64_eq))

private def box27686_20_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram797_run64 0 0 1 10 (104582511931712) false).map Grid.toRows)
private def box27686_20_gram797_left : Option (Grid 12) := box27686_20_gram797_leftRows.map Grid.ofRows
private theorem box27686_20_gram797_left_eq : splitChild? row27686Orientation.signs box27686_20_gram797_run64 0 0 1 10 (104582511931712) false = box27686_20_gram797_left := by decide +kernel

private def box27686_20_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram797_run64 0 0 1 10 (104582511931712) true).map Grid.toRows)
private def box27686_20_gram797_right : Option (Grid 12) := box27686_20_gram797_rightRows.map Grid.ofRows
private theorem box27686_20_gram797_right_eq : splitChild? row27686Orientation.signs box27686_20_gram797_run64 0 0 1 10 (104582511931712) true = box27686_20_gram797_right := by decide +kernel

private def box27686_20_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram797_left.bind (run row27686Orientation.signs 19 0x7632763163b8b3a6ba8661a5a681a621862163a861a5a2738273817387a18261a6218621a321))).map Grid.toRows)
private def box27686_20_gram798_run0 : Option (Grid 12) := box27686_20_gram798_run0Rows.map Grid.ofRows
private theorem box27686_20_gram798_run0_eq : (box27686_20_gram797_left.bind (run row27686Orientation.signs 19 0x7632763163b8b3a6ba8661a5a681a621862163a861a5a2738273817387a18261a6218621a321)) = box27686_20_gram798_run0 := by decide +kernel

private theorem box27686_20_gram798_run : box27686_20_gram797_left.bind (run row27686Orientation.signs 19 0x7632763163b8b3a6ba8661a5a681a621862163a861a5a2738273817387a18261a6218621a321) = box27686_20_gram798_run0 :=
  box27686_20_gram798_run0_eq

def box27686_20_gram798 : Tree 12 := .close 19 0x7632763163b8b3a6ba8661a5a681a621862163a861a5a2738273817387a18261a6218621a321
private theorem box27686_20_gram798_checked : box27686_20_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram797_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram798_run (by decide +kernel)

private def box27686_20_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram797_right.bind (run row27686Orientation.signs 32 0x7032326163b996b898b6b3a6ba8661a5a681b381a62186219840964096b884a7b1a6ba8664a561a5b165a2738273817380736072763287a1a6816471547182614031a6218621a32163216021984084a743a7b58661a5a27382738173807387a185a175a154a18571a471a371a6218621))).map Grid.toRows)
private def box27686_20_gram799_run0 : Option (Grid 12) := box27686_20_gram799_run0Rows.map Grid.ofRows
private theorem box27686_20_gram799_run0_eq : (box27686_20_gram797_right.bind (run row27686Orientation.signs 32 0x7032326163b996b898b6b3a6ba8661a5a681b381a62186219840964096b884a7b1a6ba8664a561a5b165a2738273817380736072763287a1a6816471547182614031a6218621a32163216021984084a743a7b58661a5a27382738173807387a185a175a154a18571a471a371a6218621)) = box27686_20_gram799_run0 := by decide +kernel

private def box27686_20_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram799_run0.bind (run row27686Orientation.signs 24 0x7032326163b996b898b6b3a6ba8661a5a681b381a62186219840964096b884a7b1a6ba8664a561a5b165a27382738173))).map Grid.toRows)
private def box27686_20_gram799_run32 : Option (Grid 12) := box27686_20_gram799_run32Rows.map Grid.ofRows
private theorem box27686_20_gram799_run32_eq : (box27686_20_gram799_run0.bind (run row27686Orientation.signs 24 0x7032326163b996b898b6b3a6ba8661a5a681b381a62186219840964096b884a7b1a6ba8664a561a5b165a27382738173)) = box27686_20_gram799_run32 := by decide +kernel

private theorem box27686_20_gram799_run : box27686_20_gram797_right.bind (run row27686Orientation.signs 56 0x7032326163b996b898b6b3a6ba8661a5a681b381a62186219840964096b884a7b1a6ba8664a561a5b165a2738273817380736072763287a1a6816471547182614031a6218621a32163216021984084a743a7b58661a5a27382738173807387a185a175a154a18571a471a371a6218621) = box27686_20_gram799_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x7032326163b996b898b6b3a6ba8661a5a681b381a62186219840964096b884a7b1a6ba8664a561a5b165a2738273817380736072763287a1a6816471547182614031a6218621a32163216021984084a743a7b58661a5a27382738173807387a185a175a154a18571a471a371a6218621 box27686_20_gram799_run0_eq (box27686_20_gram799_run32_eq)

def box27686_20_gram799 : Tree 12 := .close 56 0x7032326163b996b898b6b3a6ba8661a5a681b381a62186219840964096b884a7b1a6ba8664a561a5b165a2738273817380736072763287a1a6816471547182614031a6218621a32163216021984084a743a7b58661a5a27382738173807387a185a175a154a18571a471a371a6218621
private theorem box27686_20_gram799_checked : box27686_20_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram797_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram799_run (by decide +kernel)

def box27686_20_gram797 : Tree 12 := .split 72 0x8173763287a1a27382738173713287a1a37170314031762163212130321043a761a581732173713287a14371a6212130321061a5a27381732173713287a1a371a6212130321081737132703287a18173217387a121303210a2738173713287a1213032108173217387a1817387a18173713287a12130321061a581732173713287a1a62121303210a27381732173a371 1 10 (104582511931712) box27686_20_gram798 box27686_20_gram799
private theorem box27686_20_gram797_checked : box27686_20_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram796_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram797_run box27686_20_gram797_left_eq box27686_20_gram797_right_eq box27686_20_gram798_checked box27686_20_gram799_checked

private def box27686_20_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram796_right.bind (run row27686Orientation.signs 32 0x817387a161a5817387a1a621321061a58173217387a1a6212130321061a5817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a621321061a5817387a1a62121303210a2738173217387a1817387a1213032108173217387a140312130321043a781732173))).map Grid.toRows)
private def box27686_20_gram800_run0 : Option (Grid 12) := box27686_20_gram800_run0Rows.map Grid.ofRows
private theorem box27686_20_gram800_run0_eq : (box27686_20_gram796_right.bind (run row27686Orientation.signs 32 0x817387a161a5817387a1a621321061a58173217387a1a6212130321061a5817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a621321061a5817387a1a62121303210a2738173217387a1817387a1213032108173217387a140312130321043a781732173)) = box27686_20_gram800_run0 := by decide +kernel

private def box27686_20_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram800_run0.bind (run row27686Orientation.signs 24 0x817387a161a5817387a1a621321061a58173217387a1a6212130321061a5817387a1a6212130321061a58173217387a1))).map Grid.toRows)
private def box27686_20_gram800_run32 : Option (Grid 12) := box27686_20_gram800_run32Rows.map Grid.ofRows
private theorem box27686_20_gram800_run32_eq : (box27686_20_gram800_run0.bind (run row27686Orientation.signs 24 0x817387a161a5817387a1a621321061a58173217387a1a6212130321061a5817387a1a6212130321061a58173217387a1)) = box27686_20_gram800_run32 := by decide +kernel

private theorem box27686_20_gram800_run : box27686_20_gram796_right.bind (run row27686Orientation.signs 56 0x817387a161a5817387a1a621321061a58173217387a1a6212130321061a5817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a621321061a5817387a1a62121303210a2738173217387a1817387a1213032108173217387a140312130321043a781732173) = box27686_20_gram800_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x817387a161a5817387a1a621321061a58173217387a1a6212130321061a5817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a621321061a5817387a1a62121303210a2738173217387a1817387a1213032108173217387a140312130321043a781732173 box27686_20_gram800_run0_eq (box27686_20_gram800_run32_eq)

private def box27686_20_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram800_run32 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram800_left : Option (Grid 12) := box27686_20_gram800_leftRows.map Grid.ofRows
private theorem box27686_20_gram800_left_eq : splitChild? row27686Orientation.signs box27686_20_gram800_run32 0 0 1 7 (-35859546445317) false = box27686_20_gram800_left := by decide +kernel

private def box27686_20_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram800_run32 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram800_right : Option (Grid 12) := box27686_20_gram800_rightRows.map Grid.ofRows
private theorem box27686_20_gram800_right_eq : splitChild? row27686Orientation.signs box27686_20_gram800_run32 0 0 1 7 (-35859546445317) true = box27686_20_gram800_right := by decide +kernel

private def box27686_20_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram800_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186219840914096b861a584938273817380739143843287a1437142314031a6218621984084a743a7a27382738173807387a1a4718471a371437170317621))).map Grid.toRows)
private def box27686_20_gram801_run0 : Option (Grid 12) := box27686_20_gram801_run0Rows.map Grid.ofRows
private theorem box27686_20_gram801_run0_eq : (box27686_20_gram800_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186219840914096b861a584938273817380739143843287a1437142314031a6218621984084a743a7a27382738173807387a1a4718471a371437170317621)) = box27686_20_gram801_run0 := by decide +kernel

private def box27686_20_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram801_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671))).map Grid.toRows)
private def box27686_20_gram801_run32 : Option (Grid 12) := box27686_20_gram801_run32Rows.map Grid.ofRows
private theorem box27686_20_gram801_run32_eq : (box27686_20_gram801_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671)) = box27686_20_gram801_run32 := by decide +kernel

private theorem box27686_20_gram801_run : box27686_20_gram800_left.bind (run row27686Orientation.signs 36 0x86b996b898b69671973186219840914096b861a584938273817380739143843287a1437142314031a6218621984084a743a7a27382738173807387a1a4718471a371437170317621) = box27686_20_gram801_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b69671973186219840914096b861a584938273817380739143843287a1437142314031a6218621984084a743a7a27382738173807387a1a4718471a371437170317621 box27686_20_gram801_run0_eq (box27686_20_gram801_run32_eq)

def box27686_20_gram801 : Tree 12 := .close 36 0x86b996b898b69671973186219840914096b861a584938273817380739143843287a1437142314031a6218621984084a743a7a27382738173807387a1a4718471a371437170317621
private theorem box27686_20_gram801_checked : box27686_20_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram800_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram801_run (by decide +kernel)

private def box27686_20_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram800_right.bind (run row27686Orientation.signs 32 0x71535362321063b996b8b39898b65273217386717621984096402130321096b898b664a561a581732173807384a26072703287a1a6818671647182614231a62176216021984096402130321064a56175a273827381732173807384a26072703287a164715371826142314031a6218621762160212130321084a743a76175a27382738173217387a175a1a4715471a371437170317621))).map Grid.toRows)
private def box27686_20_gram802_run0 : Option (Grid 12) := box27686_20_gram802_run0Rows.map Grid.ofRows
private theorem box27686_20_gram802_run0_eq : (box27686_20_gram800_right.bind (run row27686Orientation.signs 32 0x71535362321063b996b8b39898b65273217386717621984096402130321096b898b664a561a581732173807384a26072703287a1a6818671647182614231a62176216021984096402130321064a56175a273827381732173807384a26072703287a164715371826142314031a6218621762160212130321084a743a76175a27382738173217387a175a1a4715471a371437170317621)) = box27686_20_gram802_run0 := by decide +kernel

private def box27686_20_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram802_run0.bind (run row27686Orientation.signs 32 0x71535362321063b996b8b39898b65273217386717621984096402130321096b898b664a561a581732173807384a26072703287a1a6818671647182614231a62176216021984096402130321064a56175a27382738173))).map Grid.toRows)
private def box27686_20_gram802_run32 : Option (Grid 12) := box27686_20_gram802_run32Rows.map Grid.ofRows
private theorem box27686_20_gram802_run32_eq : (box27686_20_gram802_run0.bind (run row27686Orientation.signs 32 0x71535362321063b996b8b39898b65273217386717621984096402130321096b898b664a561a581732173807384a26072703287a1a6818671647182614231a62176216021984096402130321064a56175a27382738173)) = box27686_20_gram802_run32 := by decide +kernel

private def box27686_20_gram802_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram802_run32.bind (run row27686Orientation.signs 11 0x71535362321063b996b8b39898b65273217386717621))).map Grid.toRows)
private def box27686_20_gram802_run64 : Option (Grid 12) := box27686_20_gram802_run64Rows.map Grid.ofRows
private theorem box27686_20_gram802_run64_eq : (box27686_20_gram802_run32.bind (run row27686Orientation.signs 11 0x71535362321063b996b8b39898b65273217386717621)) = box27686_20_gram802_run64 := by decide +kernel

private theorem box27686_20_gram802_run : box27686_20_gram800_right.bind (run row27686Orientation.signs 75 0x71535362321063b996b8b39898b65273217386717621984096402130321096b898b664a561a581732173807384a26072703287a1a6818671647182614231a62176216021984096402130321064a56175a273827381732173807384a26072703287a164715371826142314031a6218621762160212130321084a743a76175a27382738173217387a175a1a4715471a371437170317621) = box27686_20_gram802_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x71535362321063b996b8b39898b65273217386717621984096402130321096b898b664a561a581732173807384a26072703287a1a6818671647182614231a62176216021984096402130321064a56175a273827381732173807384a26072703287a164715371826142314031a6218621762160212130321084a743a76175a27382738173217387a175a1a4715471a371437170317621 box27686_20_gram802_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x71535362321063b996b8b39898b65273217386717621984096402130321096b898b664a561a581732173807384a26072703287a1a6818671647182614231a62176216021984096402130321064a56175a27382738173 box27686_20_gram802_run32_eq (box27686_20_gram802_run64_eq))

def box27686_20_gram802 : Tree 12 := .close 75 0x71535362321063b996b8b39898b65273217386717621984096402130321096b898b664a561a581732173807384a26072703287a1a6818671647182614231a62176216021984096402130321064a56175a273827381732173807384a26072703287a164715371826142314031a6218621762160212130321084a743a76175a27382738173217387a175a1a4715471a371437170317621
private theorem box27686_20_gram802_checked : box27686_20_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram800_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram802_run (by decide +kernel)

def box27686_20_gram800 : Tree 12 := .split 56 0x817387a161a5817387a1a621321061a58173217387a1a6212130321061a5817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a621321061a5817387a1a62121303210a2738173217387a1817387a1213032108173217387a140312130321043a781732173 1 7 (-35859546445317) box27686_20_gram801 box27686_20_gram802
private theorem box27686_20_gram800_checked : box27686_20_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram796_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram800_run box27686_20_gram800_left_eq box27686_20_gram800_right_eq box27686_20_gram801_checked box27686_20_gram802_checked

def box27686_20_gram796 : Tree 12 := .split 11 0x615287a187a352737653637275a154a1a471a3713210 3 7 (29467159600769) box27686_20_gram797 box27686_20_gram800
private theorem box27686_20_gram796_checked : box27686_20_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram790_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram796_run box27686_20_gram796_left_eq box27686_20_gram796_right_eq box27686_20_gram797_checked box27686_20_gram800_checked

def box27686_20_gram790 : Tree 12 := .split 10 0x2173213032102173213032102173213032102173 1 10 (93128684350646) box27686_20_gram791 box27686_20_gram796
theorem box27686_20_gram790_checked : box27686_20_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram776_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram790_run box27686_20_gram790_left_eq box27686_20_gram790_right_eq box27686_20_gram791_checked box27686_20_gram796_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
