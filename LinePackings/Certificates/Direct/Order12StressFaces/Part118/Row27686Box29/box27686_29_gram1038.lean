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
private def box27686_29_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1030_right.bind (run row27686Orientation.signs 29 0x61a5a2732173213032102173213032102173a653765363525371213032105273217340312130632032102173607275a1a3714371703121303210))).map Grid.toRows)
private def box27686_29_gram1038_run0 : Option (Grid 12) := box27686_29_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1038_run0_eq : (box27686_29_gram1030_right.bind (run row27686Orientation.signs 29 0x61a5a2732173213032102173213032102173a653765363525371213032105273217340312130632032102173607275a1a3714371703121303210)) = box27686_29_gram1038_run0 := by decide +kernel

private theorem box27686_29_gram1038_run : box27686_29_gram1030_right.bind (run row27686Orientation.signs 29 0x61a5a2732173213032102173213032102173a653765363525371213032105273217340312130632032102173607275a1a3714371703121303210) = box27686_29_gram1038_run0 :=
  box27686_29_gram1038_run0_eq

private def box27686_29_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1038_run0 0 0 1 10 (126321816234787) false).map Grid.toRows)
private def box27686_29_gram1038_left : Option (Grid 12) := box27686_29_gram1038_leftRows.map Grid.ofRows
private theorem box27686_29_gram1038_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1038_run0 0 0 1 10 (126321816234787) false = box27686_29_gram1038_left := by decide +kernel

private def box27686_29_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1038_run0 0 0 1 10 (126321816234787) true).map Grid.toRows)
private def box27686_29_gram1038_right : Option (Grid 12) := box27686_29_gram1038_rightRows.map Grid.ofRows
private theorem box27686_29_gram1038_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1038_run0 0 0 1 10 (126321816234787) true = box27686_29_gram1038_right := by decide +kernel

private def box27686_29_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1038_left.bind (run row27686Orientation.signs 32 0x8471a94090a3a940984061a590a3817380736352763287a184715031a621a94061a5a27352738173635254715371a031a6212130321084a761a587a352732173a07387a175a1a471a371a62121303210))).map Grid.toRows)
private def box27686_29_gram1039_run0 : Option (Grid 12) := box27686_29_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1039_run0_eq : (box27686_29_gram1038_left.bind (run row27686Orientation.signs 32 0x8471a94090a3a940984061a590a3817380736352763287a184715031a621a94061a5a27352738173635254715371a031a6212130321084a761a587a352732173a07387a175a1a471a371a62121303210)) = box27686_29_gram1039_run0 := by decide +kernel

private def box27686_29_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1039_run0.bind (run row27686Orientation.signs 8 0x8471a94090a3a940984061a590a38173))).map Grid.toRows)
private def box27686_29_gram1039_run32 : Option (Grid 12) := box27686_29_gram1039_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1039_run32_eq : (box27686_29_gram1039_run0.bind (run row27686Orientation.signs 8 0x8471a94090a3a940984061a590a38173)) = box27686_29_gram1039_run32 := by decide +kernel

private theorem box27686_29_gram1039_run : box27686_29_gram1038_left.bind (run row27686Orientation.signs 40 0x8471a94090a3a940984061a590a3817380736352763287a184715031a621a94061a5a27352738173635254715371a031a6212130321084a761a587a352732173a07387a175a1a471a371a62121303210) = box27686_29_gram1039_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8471a94090a3a940984061a590a3817380736352763287a184715031a621a94061a5a27352738173635254715371a031a6212130321084a761a587a352732173a07387a175a1a471a371a62121303210 box27686_29_gram1039_run0_eq (box27686_29_gram1039_run32_eq)

private def box27686_29_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1039_run32 0 0 3 7 (15508197612838) false).map Grid.toRows)
private def box27686_29_gram1039_left : Option (Grid 12) := box27686_29_gram1039_leftRows.map Grid.ofRows
private theorem box27686_29_gram1039_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1039_run32 0 0 3 7 (15508197612838) false = box27686_29_gram1039_left := by decide +kernel

private def box27686_29_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1039_run32 0 0 3 7 (15508197612838) true).map Grid.toRows)
private def box27686_29_gram1039_right : Option (Grid 12) := box27686_29_gram1039_rightRows.map Grid.ofRows
private theorem box27686_29_gram1039_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1039_run32 0 0 3 7 (15508197612838) true = box27686_29_gram1039_right := by decide +kernel

private def box27686_29_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1039_left.bind (run row27686Orientation.signs 32 0x98b6968363526371862198402130321086b996b898b661a582a390a38493a2738273527381732173807387a196718471537197314031a62186217621a940984091402130321087a375a382a390a380a38493a273827381732173a073807391437632a371537143717031))).map Grid.toRows)
private def box27686_29_gram1040_run0 : Option (Grid 12) := box27686_29_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1040_run0_eq : (box27686_29_gram1039_left.bind (run row27686Orientation.signs 32 0x98b6968363526371862198402130321086b996b898b661a582a390a38493a2738273527381732173807387a196718471537197314031a62186217621a940984091402130321087a375a382a390a380a38493a273827381732173a073807391437632a371537143717031)) = box27686_29_gram1040_run0 := by decide +kernel

private def box27686_29_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1040_run0.bind (run row27686Orientation.signs 21 0x98b6968363526371862198402130321086b996b898b661a582a390a38493a27382735273817321738073))).map Grid.toRows)
private def box27686_29_gram1040_run32 : Option (Grid 12) := box27686_29_gram1040_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1040_run32_eq : (box27686_29_gram1040_run0.bind (run row27686Orientation.signs 21 0x98b6968363526371862198402130321086b996b898b661a582a390a38493a27382735273817321738073)) = box27686_29_gram1040_run32 := by decide +kernel

private theorem box27686_29_gram1040_run : box27686_29_gram1039_left.bind (run row27686Orientation.signs 53 0x98b6968363526371862198402130321086b996b898b661a582a390a38493a2738273527381732173807387a196718471537197314031a62186217621a940984091402130321087a375a382a390a380a38493a273827381732173a073807391437632a371537143717031) = box27686_29_gram1040_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b6968363526371862198402130321086b996b898b661a582a390a38493a2738273527381732173807387a196718471537197314031a62186217621a940984091402130321087a375a382a390a380a38493a273827381732173a073807391437632a371537143717031 box27686_29_gram1040_run0_eq (box27686_29_gram1040_run32_eq)

def box27686_29_gram1040 : Tree 12 := .close 53 0x98b6968363526371862198402130321086b996b898b661a582a390a38493a2738273527381732173807387a196718471537197314031a62186217621a940984091402130321087a375a382a390a380a38493a273827381732173a073807391437632a371537143717031
private theorem box27686_29_gram1040_checked : box27686_29_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1039_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1040_run (by decide +kernel)

private def box27686_29_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1039_right.bind (run row27686Orientation.signs 32 0x409696a564a5a695a685957485a390a3a6936493a9839683a0739753a3826072956263528571637182617621a9409840321086b996b898b661a5957492a390a3a273527381732173605287a164a19671847197314031a62186217621a94098409140321087a382a390a380a38493a2738273527381732173a073807350739143a37143717031))).map Grid.toRows)
private def box27686_29_gram1041_run0 : Option (Grid 12) := box27686_29_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1041_run0_eq : (box27686_29_gram1039_right.bind (run row27686Orientation.signs 32 0x409696a564a5a695a685957485a390a3a6936493a9839683a0739753a3826072956263528571637182617621a9409840321086b996b898b661a5957492a390a3a273527381732173605287a164a19671847197314031a62186217621a94098409140321087a382a390a380a38493a2738273527381732173a073807350739143a37143717031)) = box27686_29_gram1041_run0 := by decide +kernel

private def box27686_29_gram1041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1041_run0.bind (run row27686Orientation.signs 32 0x409696a564a5a695a685957485a390a3a6936493a9839683a0739753a3826072956263528571637182617621a9409840321086b996b898b661a5957492a390a3a27352738173))).map Grid.toRows)
private def box27686_29_gram1041_run32 : Option (Grid 12) := box27686_29_gram1041_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1041_run32_eq : (box27686_29_gram1041_run0.bind (run row27686Orientation.signs 32 0x409696a564a5a695a685957485a390a3a6936493a9839683a0739753a3826072956263528571637182617621a9409840321086b996b898b661a5957492a390a3a27352738173)) = box27686_29_gram1041_run32 := by decide +kernel

private def box27686_29_gram1041_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1041_run32.bind (run row27686Orientation.signs 3 0x409696a564a5))).map Grid.toRows)
private def box27686_29_gram1041_run64 : Option (Grid 12) := box27686_29_gram1041_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1041_run64_eq : (box27686_29_gram1041_run32.bind (run row27686Orientation.signs 3 0x409696a564a5)) = box27686_29_gram1041_run64 := by decide +kernel

private theorem box27686_29_gram1041_run : box27686_29_gram1039_right.bind (run row27686Orientation.signs 67 0x409696a564a5a695a685957485a390a3a6936493a9839683a0739753a3826072956263528571637182617621a9409840321086b996b898b661a5957492a390a3a273527381732173605287a164a19671847197314031a62186217621a94098409140321087a382a390a380a38493a2738273527381732173a073807350739143a37143717031) = box27686_29_gram1041_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x409696a564a5a695a685957485a390a3a6936493a9839683a0739753a3826072956263528571637182617621a9409840321086b996b898b661a5957492a390a3a273527381732173605287a164a19671847197314031a62186217621a94098409140321087a382a390a380a38493a2738273527381732173a073807350739143a37143717031 box27686_29_gram1041_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x409696a564a5a695a685957485a390a3a6936493a9839683a0739753a3826072956263528571637182617621a9409840321086b996b898b661a5957492a390a3a27352738173 box27686_29_gram1041_run32_eq (box27686_29_gram1041_run64_eq))

def box27686_29_gram1041 : Tree 12 := .close 67 0x409696a564a5a695a685957485a390a3a6936493a9839683a0739753a3826072956263528571637182617621a9409840321086b996b898b661a5957492a390a3a273527381732173605287a164a19671847197314031a62186217621a94098409140321087a382a390a380a38493a2738273527381732173a073807350739143a37143717031
private theorem box27686_29_gram1041_checked : box27686_29_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1039_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1041_run (by decide +kernel)

def box27686_29_gram1039 : Tree 12 := .split 40 0x8471a94090a3a940984061a590a3817380736352763287a184715031a621a94061a5a27352738173635254715371a031a6212130321084a761a587a352732173a07387a175a1a471a371a62121303210 3 7 (15508197612838) box27686_29_gram1040 box27686_29_gram1041
private theorem box27686_29_gram1039_checked : box27686_29_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1038_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1039_run box27686_29_gram1039_left_eq box27686_29_gram1039_right_eq box27686_29_gram1040_checked box27686_29_gram1041_checked

private def box27686_29_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1038_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_29_gram1042_run0 : Option (Grid 12) := box27686_29_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1042_run0_eq : (box27686_29_gram1038_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_29_gram1042_run0 := by decide +kernel

private theorem box27686_29_gram1042_run : box27686_29_gram1038_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_29_gram1042_run0 :=
  box27686_29_gram1042_run0_eq

private def box27686_29_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1042_run0 0 0 3 7 (15508197612838) false).map Grid.toRows)
private def box27686_29_gram1042_left : Option (Grid 12) := box27686_29_gram1042_leftRows.map Grid.ofRows
private theorem box27686_29_gram1042_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1042_run0 0 0 3 7 (15508197612838) false = box27686_29_gram1042_left := by decide +kernel

private def box27686_29_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1042_run0 0 0 3 7 (15508197612838) true).map Grid.toRows)
private def box27686_29_gram1042_right : Option (Grid 12) := box27686_29_gram1042_rightRows.map Grid.ofRows
private theorem box27686_29_gram1042_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1042_run0 0 0 3 7 (15508197612838) true = box27686_29_gram1042_right := by decide +kernel

private def box27686_29_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1042_left.bind (run row27686Orientation.signs 32 0x81732173763287a182a161a5957475a38573a27382738173635287a154715371a621a94091402130321090a3a273527381732173a9402130321061a575a32173914353714031a6212130321043a787a375a3a2732173a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram1043_run0 : Option (Grid 12) := box27686_29_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1043_run0_eq : (box27686_29_gram1042_left.bind (run row27686Orientation.signs 32 0x81732173763287a182a161a5957475a38573a27382738173635287a154715371a621a94091402130321090a3a273527381732173a9402130321061a575a32173914353714031a6212130321043a787a375a3a2732173a073a371537143717031)) = box27686_29_gram1043_run0 := by decide +kernel

private def box27686_29_gram1043_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1043_run0.bind (run row27686Orientation.signs 16 0x81732173763287a182a161a5957475a38573a27382738173635287a154715371))).map Grid.toRows)
private def box27686_29_gram1043_run32 : Option (Grid 12) := box27686_29_gram1043_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1043_run32_eq : (box27686_29_gram1043_run0.bind (run row27686Orientation.signs 16 0x81732173763287a182a161a5957475a38573a27382738173635287a154715371)) = box27686_29_gram1043_run32 := by decide +kernel

private theorem box27686_29_gram1043_run : box27686_29_gram1042_left.bind (run row27686Orientation.signs 48 0x81732173763287a182a161a5957475a38573a27382738173635287a154715371a621a94091402130321090a3a273527381732173a9402130321061a575a32173914353714031a6212130321043a787a375a3a2732173a073a371537143717031) = box27686_29_gram1043_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x81732173763287a182a161a5957475a38573a27382738173635287a154715371a621a94091402130321090a3a273527381732173a9402130321061a575a32173914353714031a6212130321043a787a375a3a2732173a073a371537143717031 box27686_29_gram1043_run0_eq (box27686_29_gram1043_run32_eq)

private def box27686_29_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1043_run32 0 0 1 7 (-57452483582383) false).map Grid.toRows)
private def box27686_29_gram1043_left : Option (Grid 12) := box27686_29_gram1043_leftRows.map Grid.ofRows
private theorem box27686_29_gram1043_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1043_run32 0 0 1 7 (-57452483582383) false = box27686_29_gram1043_left := by decide +kernel

private def box27686_29_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1043_run32 0 0 1 7 (-57452483582383) true).map Grid.toRows)
private def box27686_29_gram1043_right : Option (Grid 12) := box27686_29_gram1043_rightRows.map Grid.ofRows
private theorem box27686_29_gram1043_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1043_run32 0 0 1 7 (-57452483582383) true = box27686_29_gram1043_right := by decide +kernel

private def box27686_29_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1043_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a5a69398738573965263525371973192a0a94098409610321084a787a375a390a352732173a073807395439143607275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_29_gram1044_run0 : Option (Grid 12) := box27686_29_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1044_run0_eq : (box27686_29_gram1043_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a5a69398738573965263525371973192a0a94098409610321084a787a375a390a352732173a073807395439143607275a1a4715471a371537143717031)) = box27686_29_gram1044_run0 := by decide +kernel

private def box27686_29_gram1044_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1044_run0.bind (run row27686Orientation.signs 2 0x63b8b398))).map Grid.toRows)
private def box27686_29_gram1044_run32 : Option (Grid 12) := box27686_29_gram1044_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1044_run32_eq : (box27686_29_gram1044_run0.bind (run row27686Orientation.signs 2 0x63b8b398)) = box27686_29_gram1044_run32 := by decide +kernel

private theorem box27686_29_gram1044_run : box27686_29_gram1043_left.bind (run row27686Orientation.signs 34 0x63b8b39898b686a5a69398738573965263525371973192a0a94098409610321084a787a375a390a352732173a073807395439143607275a1a4715471a371537143717031) = box27686_29_gram1044_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b8b39898b686a5a69398738573965263525371973192a0a94098409610321084a787a375a390a352732173a073807395439143607275a1a4715471a371537143717031 box27686_29_gram1044_run0_eq (box27686_29_gram1044_run32_eq)

def box27686_29_gram1044 : Tree 12 := .close 34 0x63b8b39898b686a5a69398738573965263525371973192a0a94098409610321084a787a375a390a352732173a073807395439143607275a1a4715471a371537143717031
private theorem box27686_29_gram1044_checked : box27686_29_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1043_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1044_run (by decide +kernel)

private def box27686_29_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1043_right.bind (run row27686Orientation.signs 32 0x63a996b898b6987386739652635253719731a621762192a0a94098402130321086b984a798b661a587a375a390a3a27352732173a073807398539543914387a175a19671a4715471a37163715371437197317031a62186217621))).map Grid.toRows)
private def box27686_29_gram1045_run0 : Option (Grid 12) := box27686_29_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1045_run0_eq : (box27686_29_gram1043_right.bind (run row27686Orientation.signs 32 0x63a996b898b6987386739652635253719731a621762192a0a94098402130321086b984a798b661a587a375a390a3a27352732173a073807398539543914387a175a19671a4715471a37163715371437197317031a62186217621)) = box27686_29_gram1045_run0 := by decide +kernel

private def box27686_29_gram1045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1045_run0.bind (run row27686Orientation.signs 13 0x63a996b898b6987386739652635253719731a621762192a0a940))).map Grid.toRows)
private def box27686_29_gram1045_run32 : Option (Grid 12) := box27686_29_gram1045_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1045_run32_eq : (box27686_29_gram1045_run0.bind (run row27686Orientation.signs 13 0x63a996b898b6987386739652635253719731a621762192a0a940)) = box27686_29_gram1045_run32 := by decide +kernel

private theorem box27686_29_gram1045_run : box27686_29_gram1043_right.bind (run row27686Orientation.signs 45 0x63a996b898b6987386739652635253719731a621762192a0a94098402130321086b984a798b661a587a375a390a3a27352732173a073807398539543914387a175a19671a4715471a37163715371437197317031a62186217621) = box27686_29_gram1045_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63a996b898b6987386739652635253719731a621762192a0a94098402130321086b984a798b661a587a375a390a3a27352732173a073807398539543914387a175a19671a4715471a37163715371437197317031a62186217621 box27686_29_gram1045_run0_eq (box27686_29_gram1045_run32_eq)

def box27686_29_gram1045 : Tree 12 := .close 45 0x63a996b898b6987386739652635253719731a621762192a0a94098402130321086b984a798b661a587a375a390a3a27352732173a073807398539543914387a175a19671a4715471a37163715371437197317031a62186217621
private theorem box27686_29_gram1045_checked : box27686_29_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1043_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1045_run (by decide +kernel)

def box27686_29_gram1043 : Tree 12 := .split 48 0x81732173763287a182a161a5957475a38573a27382738173635287a154715371a621a94091402130321090a3a273527381732173a9402130321061a575a32173914353714031a6212130321043a787a375a3a2732173a073a371537143717031 1 7 (-57452483582383) box27686_29_gram1044 box27686_29_gram1045
private theorem box27686_29_gram1043_checked : box27686_29_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1042_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1043_run box27686_29_gram1043_left_eq box27686_29_gram1043_right_eq box27686_29_gram1044_checked box27686_29_gram1045_checked

private def box27686_29_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1042_right.bind (run row27686Orientation.signs 32 0x61a5763287a1217363525371a621a9409140321061a590a38573a273827352738173217387a182a1a9403210957475a381732173914387a1547153714031a621321043a787a375a3a2732173a073a3717031))).map Grid.toRows)
private def box27686_29_gram1046_run0 : Option (Grid 12) := box27686_29_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1046_run0_eq : (box27686_29_gram1042_right.bind (run row27686Orientation.signs 32 0x61a5763287a1217363525371a621a9409140321061a590a38573a273827352738173217387a182a1a9403210957475a381732173914387a1547153714031a621321043a787a375a3a2732173a073a3717031)) = box27686_29_gram1046_run0 := by decide +kernel

private def box27686_29_gram1046_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1046_run0.bind (run row27686Orientation.signs 9 0x61a5763287a1217363525371a621a9409140))).map Grid.toRows)
private def box27686_29_gram1046_run32 : Option (Grid 12) := box27686_29_gram1046_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1046_run32_eq : (box27686_29_gram1046_run0.bind (run row27686Orientation.signs 9 0x61a5763287a1217363525371a621a9409140)) = box27686_29_gram1046_run32 := by decide +kernel

private theorem box27686_29_gram1046_run : box27686_29_gram1042_right.bind (run row27686Orientation.signs 41 0x61a5763287a1217363525371a621a9409140321061a590a38573a273827352738173217387a182a1a9403210957475a381732173914387a1547153714031a621321043a787a375a3a2732173a073a3717031) = box27686_29_gram1046_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a5763287a1217363525371a621a9409140321061a590a38573a273827352738173217387a182a1a9403210957475a381732173914387a1547153714031a621321043a787a375a3a2732173a073a3717031 box27686_29_gram1046_run0_eq (box27686_29_gram1046_run32_eq)

private def box27686_29_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1046_run32 0 0 1 7 (-57452483582383) false).map Grid.toRows)
private def box27686_29_gram1046_left : Option (Grid 12) := box27686_29_gram1046_leftRows.map Grid.ofRows
private theorem box27686_29_gram1046_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1046_run32 0 0 1 7 (-57452483582383) false = box27686_29_gram1046_left := by decide +kernel

private def box27686_29_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1046_run32 0 0 1 7 (-57452483582383) true).map Grid.toRows)
private def box27686_29_gram1046_right : Option (Grid 12) := box27686_29_gram1046_rightRows.map Grid.ofRows
private theorem box27686_29_gram1046_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1046_run32 0 0 1 7 (-57452483582383) true = box27686_29_gram1046_right := by decide +kernel

private def box27686_29_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1046_left.bind (run row27686Orientation.signs 32 0x409898b69873807396529571847197314031862192a0a9409840914086b984a798b661a587a382a390a380a3a273527381732173a07398539543914375a182a19671a4715471a37153714371974197317031a621862176213210))).map Grid.toRows)
private def box27686_29_gram1047_run0 : Option (Grid 12) := box27686_29_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1047_run0_eq : (box27686_29_gram1046_left.bind (run row27686Orientation.signs 32 0x409898b69873807396529571847197314031862192a0a9409840914086b984a798b661a587a382a390a380a3a273527381732173a07398539543914375a182a19671a4715471a37153714371974197317031a621862176213210)) = box27686_29_gram1047_run0 := by decide +kernel

private def box27686_29_gram1047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1047_run0.bind (run row27686Orientation.signs 13 0x409898b69873807396529571847197314031862192a0a9409840))).map Grid.toRows)
private def box27686_29_gram1047_run32 : Option (Grid 12) := box27686_29_gram1047_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1047_run32_eq : (box27686_29_gram1047_run0.bind (run row27686Orientation.signs 13 0x409898b69873807396529571847197314031862192a0a9409840)) = box27686_29_gram1047_run32 := by decide +kernel

private theorem box27686_29_gram1047_run : box27686_29_gram1046_left.bind (run row27686Orientation.signs 45 0x409898b69873807396529571847197314031862192a0a9409840914086b984a798b661a587a382a390a380a3a273527381732173a07398539543914375a182a19671a4715471a37153714371974197317031a621862176213210) = box27686_29_gram1047_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b69873807396529571847197314031862192a0a9409840914086b984a798b661a587a382a390a380a3a273527381732173a07398539543914375a182a19671a4715471a37153714371974197317031a621862176213210 box27686_29_gram1047_run0_eq (box27686_29_gram1047_run32_eq)

def box27686_29_gram1047 : Tree 12 := .close 45 0x409898b69873807396529571847197314031862192a0a9409840914086b984a798b661a587a382a390a380a3a273527381732173a07398539543914375a182a19671a4715471a37153714371974197317031a621862176213210
private theorem box27686_29_gram1047_checked : box27686_29_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1046_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1047_run (by decide +kernel)

private def box27686_29_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1046_right.bind (run row27686Orientation.signs 32 0x63a996b898b6987386739652635253719731a621762192a0a9409840321086b984a798b661a587a375a390a3a27352732173a073807398539543914375a19671a4715471a37163715371437197317031a621862176213210))).map Grid.toRows)
private def box27686_29_gram1048_run0 : Option (Grid 12) := box27686_29_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1048_run0_eq : (box27686_29_gram1046_right.bind (run row27686Orientation.signs 32 0x63a996b898b6987386739652635253719731a621762192a0a9409840321086b984a798b661a587a375a390a3a27352732173a073807398539543914375a19671a4715471a37163715371437197317031a621862176213210)) = box27686_29_gram1048_run0 := by decide +kernel

private def box27686_29_gram1048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1048_run0.bind (run row27686Orientation.signs 12 0x63a996b898b6987386739652635253719731a621762192a0))).map Grid.toRows)
private def box27686_29_gram1048_run32 : Option (Grid 12) := box27686_29_gram1048_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1048_run32_eq : (box27686_29_gram1048_run0.bind (run row27686Orientation.signs 12 0x63a996b898b6987386739652635253719731a621762192a0)) = box27686_29_gram1048_run32 := by decide +kernel

private theorem box27686_29_gram1048_run : box27686_29_gram1046_right.bind (run row27686Orientation.signs 44 0x63a996b898b6987386739652635253719731a621762192a0a9409840321086b984a798b661a587a375a390a3a27352732173a073807398539543914375a19671a4715471a37163715371437197317031a621862176213210) = box27686_29_gram1048_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63a996b898b6987386739652635253719731a621762192a0a9409840321086b984a798b661a587a375a390a3a27352732173a073807398539543914375a19671a4715471a37163715371437197317031a621862176213210 box27686_29_gram1048_run0_eq (box27686_29_gram1048_run32_eq)

def box27686_29_gram1048 : Tree 12 := .close 44 0x63a996b898b6987386739652635253719731a621762192a0a9409840321086b984a798b661a587a375a390a3a27352732173a073807398539543914375a19671a4715471a37163715371437197317031a621862176213210
private theorem box27686_29_gram1048_checked : box27686_29_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1046_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1048_run (by decide +kernel)

def box27686_29_gram1046 : Tree 12 := .split 41 0x61a5763287a1217363525371a621a9409140321061a590a38573a273827352738173217387a182a1a9403210957475a381732173914387a1547153714031a621321043a787a375a3a2732173a073a3717031 1 7 (-57452483582383) box27686_29_gram1047 box27686_29_gram1048
private theorem box27686_29_gram1046_checked : box27686_29_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1042_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1046_run box27686_29_gram1046_left_eq box27686_29_gram1046_right_eq box27686_29_gram1047_checked box27686_29_gram1048_checked

def box27686_29_gram1042 : Tree 12 := .split 1 0xa471 3 7 (15508197612838) box27686_29_gram1043 box27686_29_gram1046
private theorem box27686_29_gram1042_checked : box27686_29_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1038_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1042_run box27686_29_gram1042_left_eq box27686_29_gram1042_right_eq box27686_29_gram1043_checked box27686_29_gram1046_checked

def box27686_29_gram1038 : Tree 12 := .split 29 0x61a5a2732173213032102173213032102173a653765363525371213032105273217340312130632032102173607275a1a3714371703121303210 1 10 (126321816234787) box27686_29_gram1039 box27686_29_gram1042
theorem box27686_29_gram1038_checked : box27686_29_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1030_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1038_run box27686_29_gram1038_left_eq box27686_29_gram1038_right_eq box27686_29_gram1039_checked box27686_29_gram1042_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
