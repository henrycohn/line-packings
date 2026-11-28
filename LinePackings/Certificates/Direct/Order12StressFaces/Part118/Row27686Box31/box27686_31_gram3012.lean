module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram3012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3011_left.bind (run row27686Orientation.signs 22 0xa65376a2635232a0a2735273537132a075a3a273537132a075a3a2736372a03132102173a072a37170312130))).map Grid.toRows)
private def box27686_31_gram3012_run0 : Option (Grid 12) := box27686_31_gram3012_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3012_run0_eq : (box27686_31_gram3011_left.bind (run row27686Orientation.signs 22 0xa65376a2635232a0a2735273537132a075a3a273537132a075a3a2736372a03132102173a072a37170312130)) = box27686_31_gram3012_run0 := by decide +kernel

private theorem box27686_31_gram3012_run : box27686_31_gram3011_left.bind (run row27686Orientation.signs 22 0xa65376a2635232a0a2735273537132a075a3a273537132a075a3a2736372a03132102173a072a37170312130) = box27686_31_gram3012_run0 :=
  box27686_31_gram3012_run0_eq

private def box27686_31_gram3012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3012_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram3012_left : Option (Grid 12) := box27686_31_gram3012_leftRows.map Grid.ofRows
private theorem box27686_31_gram3012_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3012_run0 0 0 1 10 (153676122173985) false = box27686_31_gram3012_left := by decide +kernel

private def box27686_31_gram3012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3012_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram3012_right : Option (Grid 12) := box27686_31_gram3012_rightRows.map Grid.ofRows
private theorem box27686_31_gram3012_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3012_run0 0 0 1 10 (153676122173985) true = box27686_31_gram3012_right := by decide +kernel

private def box27686_31_gram3013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3012_left.bind (run row27686Orientation.signs 5 0x974061a543a754a1a471))).map Grid.toRows)
private def box27686_31_gram3013_run0 : Option (Grid 12) := box27686_31_gram3013_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3013_run0_eq : (box27686_31_gram3012_left.bind (run row27686Orientation.signs 5 0x974061a543a754a1a471)) = box27686_31_gram3013_run0 := by decide +kernel

private theorem box27686_31_gram3013_run : box27686_31_gram3012_left.bind (run row27686Orientation.signs 5 0x974061a543a754a1a471) = box27686_31_gram3013_run0 :=
  box27686_31_gram3013_run0_eq

private def box27686_31_gram3013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3013_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram3013_left : Option (Grid 12) := box27686_31_gram3013_leftRows.map Grid.ofRows
private theorem box27686_31_gram3013_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3013_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram3013_left := by decide +kernel

private def box27686_31_gram3013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3013_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram3013_right : Option (Grid 12) := box27686_31_gram3013_rightRows.map Grid.ofRows
private theorem box27686_31_gram3013_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3013_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram3013_right := by decide +kernel

private def box27686_31_gram3014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3013_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_31_gram3014_run0 : Option (Grid 12) := box27686_31_gram3014_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3014_run0_eq : (box27686_31_gram3013_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_31_gram3014_run0 := by decide +kernel

private theorem box27686_31_gram3014_run : box27686_31_gram3013_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_31_gram3014_run0 :=
  box27686_31_gram3014_run0_eq

private def box27686_31_gram3014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3014_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram3014_left : Option (Grid 12) := box27686_31_gram3014_leftRows.map Grid.ofRows
private theorem box27686_31_gram3014_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3014_run0 0 0 3 7 (51527598439919) false = box27686_31_gram3014_left := by decide +kernel

private def box27686_31_gram3014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3014_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram3014_right : Option (Grid 12) := box27686_31_gram3014_rightRows.map Grid.ofRows
private theorem box27686_31_gram3014_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3014_run0 0 0 3 7 (51527598439919) true = box27686_31_gram3014_right := by decide +kernel

private def box27686_31_gram3015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3014_left.bind (run row27686Orientation.signs 27 0xb1938173217387a132a0b384a273817332a0a94084a7b794a27387a1817391439731a031403132a043a787a39143a072a37143717031))).map Grid.toRows)
private def box27686_31_gram3015_run0 : Option (Grid 12) := box27686_31_gram3015_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3015_run0_eq : (box27686_31_gram3014_left.bind (run row27686Orientation.signs 27 0xb1938173217387a132a0b384a273817332a0a94084a7b794a27387a1817391439731a031403132a043a787a39143a072a37143717031)) = box27686_31_gram3015_run0 := by decide +kernel

private theorem box27686_31_gram3015_run : box27686_31_gram3014_left.bind (run row27686Orientation.signs 27 0xb1938173217387a132a0b384a273817332a0a94084a7b794a27387a1817391439731a031403132a043a787a39143a072a37143717031) = box27686_31_gram3015_run0 :=
  box27686_31_gram3015_run0_eq

private def box27686_31_gram3015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3015_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram3015_left : Option (Grid 12) := box27686_31_gram3015_leftRows.map Grid.ofRows
private theorem box27686_31_gram3015_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3015_run0 0 0 1 10 (148073848626440) false = box27686_31_gram3015_left := by decide +kernel

private def box27686_31_gram3015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3015_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram3015_right : Option (Grid 12) := box27686_31_gram3015_rightRows.map Grid.ofRows
private theorem box27686_31_gram3015_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3015_run0 0 0 1 10 (148073848626440) true = box27686_31_gram3015_right := by decide +kernel

private def box27686_31_gram3016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3015_left.bind (run row27686Orientation.signs 29 0x8273217350737051862132a061a5a0515031a6218573a2738273817321735073914387a15371403132a043a761a5957475a182a1a471a031a621))).map Grid.toRows)
private def box27686_31_gram3016_run0 : Option (Grid 12) := box27686_31_gram3016_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3016_run0_eq : (box27686_31_gram3015_left.bind (run row27686Orientation.signs 29 0x8273217350737051862132a061a5a0515031a6218573a2738273817321735073914387a15371403132a043a761a5957475a182a1a471a031a621)) = box27686_31_gram3016_run0 := by decide +kernel

private theorem box27686_31_gram3016_run : box27686_31_gram3015_left.bind (run row27686Orientation.signs 29 0x8273217350737051862132a061a5a0515031a6218573a2738273817321735073914387a15371403132a043a761a5957475a182a1a471a031a621) = box27686_31_gram3016_run0 :=
  box27686_31_gram3016_run0_eq

private def box27686_31_gram3016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3016_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram3016_left : Option (Grid 12) := box27686_31_gram3016_leftRows.map Grid.ofRows
private theorem box27686_31_gram3016_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3016_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram3016_left := by decide +kernel

private def box27686_31_gram3016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3016_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram3016_right : Option (Grid 12) := box27686_31_gram3016_rightRows.map Grid.ofRows
private theorem box27686_31_gram3016_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3016_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram3016_right := by decide +kernel

private def box27686_31_gram3017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3016_left.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a3a07398a2a072605296717051973150314031a6218621762192a0a94086b998b696756175a273527381732173a07398539753954391439043a07275a19671a47164715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_31_gram3017_run0 : Option (Grid 12) := box27686_31_gram3017_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3017_run0_eq : (box27686_31_gram3016_left.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a3a07398a2a072605296717051973150314031a6218621762192a0a94086b998b696756175a273527381732173a07398539753954391439043a07275a19671a47164715471a371537143717051973170317621)) = box27686_31_gram3017_run0 := by decide +kernel

private def box27686_31_gram3017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3017_run0.bind (run row27686Orientation.signs 18 0x6431649063b960a996b8b39898b661a590a3a07398a2a072605296717051973150314031))).map Grid.toRows)
private def box27686_31_gram3017_run32 : Option (Grid 12) := box27686_31_gram3017_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3017_run32_eq : (box27686_31_gram3017_run0.bind (run row27686Orientation.signs 18 0x6431649063b960a996b8b39898b661a590a3a07398a2a072605296717051973150314031)) = box27686_31_gram3017_run32 := by decide +kernel

private theorem box27686_31_gram3017_run : box27686_31_gram3016_left.bind (run row27686Orientation.signs 50 0x6431649063b960a996b8b39898b661a590a3a07398a2a072605296717051973150314031a6218621762192a0a94086b998b696756175a273527381732173a07398539753954391439043a07275a19671a47164715471a371537143717051973170317621) = box27686_31_gram3017_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x6431649063b960a996b8b39898b661a590a3a07398a2a072605296717051973150314031a6218621762192a0a94086b998b696756175a273527381732173a07398539753954391439043a07275a19671a47164715471a371537143717051973170317621 box27686_31_gram3017_run0_eq (box27686_31_gram3017_run32_eq)

def box27686_31_gram3017 : Tree 12 := .close 50 0x6431649063b960a996b8b39898b661a590a3a07398a2a072605296717051973150314031a6218621762192a0a94086b998b696756175a273527381732173a07398539753954391439043a07275a19671a47164715471a371537143717051973170317621
private theorem box27686_31_gram3017_checked : box27686_31_gram3017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3016_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3017_run (by decide +kernel)

private def box27686_31_gram3018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3016_right.bind (run row27686Orientation.signs 32 0xb781b761762161b881b6b176b175b794b184b19381732173b781b5719731862132a084a76175b384b18487a384a39143a07287a175a1b781a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram3018_run0 : Option (Grid 12) := box27686_31_gram3018_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3018_run0_eq : (box27686_31_gram3016_right.bind (run row27686Orientation.signs 32 0xb781b761762161b881b6b176b175b794b184b19381732173b781b5719731862132a084a76175b384b18487a384a39143a07287a175a1b781a471a371437170317621)) = box27686_31_gram3018_run0 := by decide +kernel

private def box27686_31_gram3018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3018_run0.bind (run row27686Orientation.signs 1 0xb781))).map Grid.toRows)
private def box27686_31_gram3018_run32 : Option (Grid 12) := box27686_31_gram3018_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3018_run32_eq : (box27686_31_gram3018_run0.bind (run row27686Orientation.signs 1 0xb781)) = box27686_31_gram3018_run32 := by decide +kernel

private theorem box27686_31_gram3018_run : box27686_31_gram3016_right.bind (run row27686Orientation.signs 33 0xb781b761762161b881b6b176b175b794b184b19381732173b781b5719731862132a084a76175b384b18487a384a39143a07287a175a1b781a471a371437170317621) = box27686_31_gram3018_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb781b761762161b881b6b176b175b794b184b19381732173b781b5719731862132a084a76175b384b18487a384a39143a07287a175a1b781a471a371437170317621 box27686_31_gram3018_run0_eq (box27686_31_gram3018_run32_eq)

def box27686_31_gram3018 : Tree 12 := .close 33 0xb781b761762161b881b6b176b175b794b184b19381732173b781b5719731862132a084a76175b384b18487a384a39143a07287a175a1b781a471a371437170317621
private theorem box27686_31_gram3018_checked : box27686_31_gram3018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3016_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3018_run (by decide +kernel)

def box27686_31_gram3016 : Tree 12 := .split 29 0x8273217350737051862132a061a5a0515031a6218573a2738273817321735073914387a15371403132a043a761a5957475a182a1a471a031a621 1 7 (-46737551794285) box27686_31_gram3017 box27686_31_gram3018
private theorem box27686_31_gram3016_checked : box27686_31_gram3016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3015_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3016_run box27686_31_gram3016_left_eq box27686_31_gram3016_right_eq box27686_31_gram3017_checked box27686_31_gram3018_checked

private def box27686_31_gram3019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3015_right.bind (run row27686Orientation.signs 32 0x816286b186b998b681b6b17661a5b175b19381a2b7819671a62186217621984084a721a761a5b175b794b384b18497a380a3b573a273827381732173914387a1b7815371a62132a0a94084a743a781a761a587a390a3a27387a175a1a471a371a031a621))).map Grid.toRows)
private def box27686_31_gram3019_run0 : Option (Grid 12) := box27686_31_gram3019_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3019_run0_eq : (box27686_31_gram3015_right.bind (run row27686Orientation.signs 32 0x816286b186b998b681b6b17661a5b175b19381a2b7819671a62186217621984084a721a761a5b175b794b384b18497a380a3b573a273827381732173914387a1b7815371a62132a0a94084a743a781a761a587a390a3a27387a175a1a471a371a031a621)) = box27686_31_gram3019_run0 := by decide +kernel

private def box27686_31_gram3019_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3019_run0.bind (run row27686Orientation.signs 18 0x816286b186b998b681b6b17661a5b175b19381a2b7819671a62186217621984084a721a7))).map Grid.toRows)
private def box27686_31_gram3019_run32 : Option (Grid 12) := box27686_31_gram3019_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3019_run32_eq : (box27686_31_gram3019_run0.bind (run row27686Orientation.signs 18 0x816286b186b998b681b6b17661a5b175b19381a2b7819671a62186217621984084a721a7)) = box27686_31_gram3019_run32 := by decide +kernel

private theorem box27686_31_gram3019_run : box27686_31_gram3015_right.bind (run row27686Orientation.signs 50 0x816286b186b998b681b6b17661a5b175b19381a2b7819671a62186217621984084a721a761a5b175b794b384b18497a380a3b573a273827381732173914387a1b7815371a62132a0a94084a743a781a761a587a390a3a27387a175a1a471a371a031a621) = box27686_31_gram3019_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x816286b186b998b681b6b17661a5b175b19381a2b7819671a62186217621984084a721a761a5b175b794b384b18497a380a3b573a273827381732173914387a1b7815371a62132a0a94084a743a781a761a587a390a3a27387a175a1a471a371a031a621 box27686_31_gram3019_run0_eq (box27686_31_gram3019_run32_eq)

def box27686_31_gram3019 : Tree 12 := .close 50 0x816286b186b998b681b6b17661a5b175b19381a2b7819671a62186217621984084a721a761a5b175b794b384b18497a380a3b573a273827381732173914387a1b7815371a62132a0a94084a743a781a761a587a390a3a27387a175a1a471a371a031a621
private theorem box27686_31_gram3019_checked : box27686_31_gram3019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3015_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3019_run (by decide +kernel)

def box27686_31_gram3015 : Tree 12 := .split 27 0xb1938173217387a132a0b384a273817332a0a94084a7b794a27387a1817391439731a031403132a043a787a39143a072a37143717031 1 10 (148073848626440) box27686_31_gram3016 box27686_31_gram3019
private theorem box27686_31_gram3015_checked : box27686_31_gram3015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3014_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3015_run box27686_31_gram3015_left_eq box27686_31_gram3015_right_eq box27686_31_gram3016_checked box27686_31_gram3019_checked

private def box27686_31_gram3020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3014_right.bind (run row27686Orientation.signs 9 0x8173b38484a787a187a3a072a37143717031))).map Grid.toRows)
private def box27686_31_gram3020_run0 : Option (Grid 12) := box27686_31_gram3020_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3020_run0_eq : (box27686_31_gram3014_right.bind (run row27686Orientation.signs 9 0x8173b38484a787a187a3a072a37143717031)) = box27686_31_gram3020_run0 := by decide +kernel

private theorem box27686_31_gram3020_run : box27686_31_gram3014_right.bind (run row27686Orientation.signs 9 0x8173b38484a787a187a3a072a37143717031) = box27686_31_gram3020_run0 :=
  box27686_31_gram3020_run0_eq

private def box27686_31_gram3020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3020_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram3020_left : Option (Grid 12) := box27686_31_gram3020_leftRows.map Grid.ofRows
private theorem box27686_31_gram3020_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3020_run0 0 0 1 10 (148073848626440) false = box27686_31_gram3020_left := by decide +kernel

private def box27686_31_gram3020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3020_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram3020_right : Option (Grid 12) := box27686_31_gram3020_rightRows.map Grid.ofRows
private theorem box27686_31_gram3020_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3020_run0 0 0 1 10 (148073848626440) true = box27686_31_gram3020_right := by decide +kernel

private def box27686_31_gram3021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3020_left.bind (run row27686Orientation.signs 27 0x862161a582732173a62132a061a5a2732173507382a1a62132a02173a0518573a27381737051503132a087a1537140319574507375a1))).map Grid.toRows)
private def box27686_31_gram3021_run0 : Option (Grid 12) := box27686_31_gram3021_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3021_run0_eq : (box27686_31_gram3020_left.bind (run row27686Orientation.signs 27 0x862161a582732173a62132a061a5a2732173507382a1a62132a02173a0518573a27381737051503132a087a1537140319574507375a1)) = box27686_31_gram3021_run0 := by decide +kernel

private theorem box27686_31_gram3021_run : box27686_31_gram3020_left.bind (run row27686Orientation.signs 27 0x862161a582732173a62132a061a5a2732173507382a1a62132a02173a0518573a27381737051503132a087a1537140319574507375a1) = box27686_31_gram3021_run0 :=
  box27686_31_gram3021_run0_eq

private def box27686_31_gram3021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3021_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram3021_left : Option (Grid 12) := box27686_31_gram3021_leftRows.map Grid.ofRows
private theorem box27686_31_gram3021_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3021_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram3021_left := by decide +kernel

private def box27686_31_gram3021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3021_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram3021_right : Option (Grid 12) := box27686_31_gram3021_rightRows.map Grid.ofRows
private theorem box27686_31_gram3021_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3021_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram3021_right := by decide +kernel

private def box27686_31_gram3022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3021_left.bind (run row27686Orientation.signs 32 0x816281326132826132a086b963b996b8b39821a798b66175a273827381732173a07398a2a07296717051973150318621762192a032a0a94086b998b69675617587a3a27381732173a07398539753954391439043a07275a1a4715471a37153714371705170317621))).map Grid.toRows)
private def box27686_31_gram3022_run0 : Option (Grid 12) := box27686_31_gram3022_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3022_run0_eq : (box27686_31_gram3021_left.bind (run row27686Orientation.signs 32 0x816281326132826132a086b963b996b8b39821a798b66175a273827381732173a07398a2a07296717051973150318621762192a032a0a94086b998b69675617587a3a27381732173a07398539753954391439043a07275a1a4715471a37153714371705170317621)) = box27686_31_gram3022_run0 := by decide +kernel

private def box27686_31_gram3022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3022_run0.bind (run row27686Orientation.signs 20 0x816281326132826132a086b963b996b8b39821a798b66175a273827381732173a07398a2a0729671))).map Grid.toRows)
private def box27686_31_gram3022_run32 : Option (Grid 12) := box27686_31_gram3022_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3022_run32_eq : (box27686_31_gram3022_run0.bind (run row27686Orientation.signs 20 0x816281326132826132a086b963b996b8b39821a798b66175a273827381732173a07398a2a0729671)) = box27686_31_gram3022_run32 := by decide +kernel

private theorem box27686_31_gram3022_run : box27686_31_gram3021_left.bind (run row27686Orientation.signs 52 0x816281326132826132a086b963b996b8b39821a798b66175a273827381732173a07398a2a07296717051973150318621762192a032a0a94086b998b69675617587a3a27381732173a07398539753954391439043a07275a1a4715471a37153714371705170317621) = box27686_31_gram3022_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x816281326132826132a086b963b996b8b39821a798b66175a273827381732173a07398a2a07296717051973150318621762192a032a0a94086b998b69675617587a3a27381732173a07398539753954391439043a07275a1a4715471a37153714371705170317621 box27686_31_gram3022_run0_eq (box27686_31_gram3022_run32_eq)

def box27686_31_gram3022 : Tree 12 := .close 52 0x816281326132826132a086b963b996b8b39821a798b66175a273827381732173a07398a2a07296717051973150318621762192a032a0a94086b998b69675617587a3a27381732173a07398539753954391439043a07275a1a4715471a37153714371705170317621
private theorem box27686_31_gram3022_checked : box27686_31_gram3022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3021_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3022_run (by decide +kernel)

private def box27686_31_gram3023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3021_right.bind (run row27686Orientation.signs 32 0x8162813286b182b1b26132a086b921a798b6b296b17661a56175b794b193a27382738173217398a2a072b16287a1b7819671705197315031a621762192a032a0a9406175b38487a384a3b193a27381732173a0739143a07287a175a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram3023_run0 : Option (Grid 12) := box27686_31_gram3023_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3023_run0_eq : (box27686_31_gram3021_right.bind (run row27686Orientation.signs 32 0x8162813286b182b1b26132a086b921a798b6b296b17661a56175b794b193a27382738173217398a2a072b16287a1b7819671705197315031a621762192a032a0a9406175b38487a384a3b193a27381732173a0739143a07287a175a1a471a3715371437170317621)) = box27686_31_gram3023_run0 := by decide +kernel

private def box27686_31_gram3023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3023_run0.bind (run row27686Orientation.signs 20 0x8162813286b182b1b26132a086b921a798b6b296b17661a56175b794b193a27382738173217398a2))).map Grid.toRows)
private def box27686_31_gram3023_run32 : Option (Grid 12) := box27686_31_gram3023_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3023_run32_eq : (box27686_31_gram3023_run0.bind (run row27686Orientation.signs 20 0x8162813286b182b1b26132a086b921a798b6b296b17661a56175b794b193a27382738173217398a2)) = box27686_31_gram3023_run32 := by decide +kernel

private theorem box27686_31_gram3023_run : box27686_31_gram3021_right.bind (run row27686Orientation.signs 52 0x8162813286b182b1b26132a086b921a798b6b296b17661a56175b794b193a27382738173217398a2a072b16287a1b7819671705197315031a621762192a032a0a9406175b38487a384a3b193a27381732173a0739143a07287a175a1a471a3715371437170317621) = box27686_31_gram3023_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x8162813286b182b1b26132a086b921a798b6b296b17661a56175b794b193a27382738173217398a2a072b16287a1b7819671705197315031a621762192a032a0a9406175b38487a384a3b193a27381732173a0739143a07287a175a1a471a3715371437170317621 box27686_31_gram3023_run0_eq (box27686_31_gram3023_run32_eq)

def box27686_31_gram3023 : Tree 12 := .close 52 0x8162813286b182b1b26132a086b921a798b6b296b17661a56175b794b193a27382738173217398a2a072b16287a1b7819671705197315031a621762192a032a0a9406175b38487a384a3b193a27381732173a0739143a07287a175a1a471a3715371437170317621
private theorem box27686_31_gram3023_checked : box27686_31_gram3023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3021_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3023_run (by decide +kernel)

def box27686_31_gram3021 : Tree 12 := .split 27 0x862161a582732173a62132a061a5a2732173507382a1a62132a02173a0518573a27381737051503132a087a1537140319574507375a1 1 7 (-46737551794285) box27686_31_gram3022 box27686_31_gram3023
private theorem box27686_31_gram3021_checked : box27686_31_gram3021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3020_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3021_run box27686_31_gram3021_left_eq box27686_31_gram3021_right_eq box27686_31_gram3022_checked box27686_31_gram3023_checked

private def box27686_31_gram3024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3020_right.bind (run row27686Orientation.signs 32 0xb265b283b573b562b781b281b371b271b761b17661a5b17582a1b781a621762161a5b175b184b193b573a27382735273217381a2b781a62132a084a721a7b794b384b18497a3b193a273827381732173914387a15371a03132a0a94084a743a787a3a273817387a175a1a471a371a031))).map Grid.toRows)
private def box27686_31_gram3024_run0 : Option (Grid 12) := box27686_31_gram3024_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3024_run0_eq : (box27686_31_gram3020_right.bind (run row27686Orientation.signs 32 0xb265b283b573b562b781b281b371b271b761b17661a5b17582a1b781a621762161a5b175b184b193b573a27382735273217381a2b781a62132a084a721a7b794b384b18497a3b193a273827381732173914387a15371a03132a0a94084a743a787a3a273817387a175a1a471a371a031)) = box27686_31_gram3024_run0 := by decide +kernel

private def box27686_31_gram3024_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3024_run0.bind (run row27686Orientation.signs 24 0xb265b283b573b562b781b281b371b271b761b17661a5b17582a1b781a621762161a5b175b184b193b573a27382735273))).map Grid.toRows)
private def box27686_31_gram3024_run32 : Option (Grid 12) := box27686_31_gram3024_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3024_run32_eq : (box27686_31_gram3024_run0.bind (run row27686Orientation.signs 24 0xb265b283b573b562b781b281b371b271b761b17661a5b17582a1b781a621762161a5b175b184b193b573a27382735273)) = box27686_31_gram3024_run32 := by decide +kernel

private theorem box27686_31_gram3024_run : box27686_31_gram3020_right.bind (run row27686Orientation.signs 56 0xb265b283b573b562b781b281b371b271b761b17661a5b17582a1b781a621762161a5b175b184b193b573a27382735273217381a2b781a62132a084a721a7b794b384b18497a3b193a273827381732173914387a15371a03132a0a94084a743a787a3a273817387a175a1a471a371a031) = box27686_31_gram3024_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb265b283b573b562b781b281b371b271b761b17661a5b17582a1b781a621762161a5b175b184b193b573a27382735273217381a2b781a62132a084a721a7b794b384b18497a3b193a273827381732173914387a15371a03132a0a94084a743a787a3a273817387a175a1a471a371a031 box27686_31_gram3024_run0_eq (box27686_31_gram3024_run32_eq)

def box27686_31_gram3024 : Tree 12 := .close 56 0xb265b283b573b562b781b281b371b271b761b17661a5b17582a1b781a621762161a5b175b184b193b573a27382735273217381a2b781a62132a084a721a7b794b384b18497a3b193a273827381732173914387a15371a03132a0a94084a743a787a3a273817387a175a1a471a371a031
private theorem box27686_31_gram3024_checked : box27686_31_gram3024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3020_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3024_run (by decide +kernel)

def box27686_31_gram3020 : Tree 12 := .split 9 0x8173b38484a787a187a3a072a37143717031 1 10 (148073848626440) box27686_31_gram3021 box27686_31_gram3024
private theorem box27686_31_gram3020_checked : box27686_31_gram3020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3014_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3020_run box27686_31_gram3020_left_eq box27686_31_gram3020_right_eq box27686_31_gram3021_checked box27686_31_gram3024_checked

def box27686_31_gram3014 : Tree 12 := .split 1 0xa471 3 7 (51527598439919) box27686_31_gram3015 box27686_31_gram3020
private theorem box27686_31_gram3014_checked : box27686_31_gram3014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3013_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3014_run box27686_31_gram3014_left_eq box27686_31_gram3014_right_eq box27686_31_gram3015_checked box27686_31_gram3020_checked

private def box27686_31_gram3025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3013_right.bind (run row27686Orientation.signs 32 0x21b6b176b264b283b173b781b761b490b340b1756175b764b064b193b34264717621b49064756175b265b065b79475a390a3b593b493b08352732173605297315031762142a032a06450a94042a781a721a764a56175b384957480a350a3a273827352732173975395439143605253715341a03150314031762132a0213084a743a782a721a7957487a375a3a07287a1a4715471a3715371437175417031))).map Grid.toRows)
private def box27686_31_gram3025_run0 : Option (Grid 12) := box27686_31_gram3025_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3025_run0_eq : (box27686_31_gram3013_right.bind (run row27686Orientation.signs 32 0x21b6b176b264b283b173b781b761b490b340b1756175b764b064b193b34264717621b49064756175b265b065b79475a390a3b593b493b08352732173605297315031762142a032a06450a94042a781a721a764a56175b384957480a350a3a273827352732173975395439143605253715341a03150314031762132a0213084a743a782a721a7957487a375a3a07287a1a4715471a3715371437175417031)) = box27686_31_gram3025_run0 := by decide +kernel

private def box27686_31_gram3025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3025_run0.bind (run row27686Orientation.signs 32 0x21b6b176b264b283b173b781b761b490b340b1756175b764b064b193b34264717621b49064756175b265b065b79475a390a3b593b493b08352732173605297315031762142a032a06450a94042a781a721a764a56175b384957480a350a3))).map Grid.toRows)
private def box27686_31_gram3025_run32 : Option (Grid 12) := box27686_31_gram3025_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3025_run32_eq : (box27686_31_gram3025_run0.bind (run row27686Orientation.signs 32 0x21b6b176b264b283b173b781b761b490b340b1756175b764b064b193b34264717621b49064756175b265b065b79475a390a3b593b493b08352732173605297315031762142a032a06450a94042a781a721a764a56175b384957480a350a3)) = box27686_31_gram3025_run32 := by decide +kernel

private def box27686_31_gram3025_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3025_run32.bind (run row27686Orientation.signs 15 0x21b6b176b264b283b173b781b761b490b340b1756175b764b064b193b342))).map Grid.toRows)
private def box27686_31_gram3025_run64 : Option (Grid 12) := box27686_31_gram3025_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3025_run64_eq : (box27686_31_gram3025_run32.bind (run row27686Orientation.signs 15 0x21b6b176b264b283b173b781b761b490b340b1756175b764b064b193b342)) = box27686_31_gram3025_run64 := by decide +kernel

private theorem box27686_31_gram3025_run : box27686_31_gram3013_right.bind (run row27686Orientation.signs 79 0x21b6b176b264b283b173b781b761b490b340b1756175b764b064b193b34264717621b49064756175b265b065b79475a390a3b593b493b08352732173605297315031762142a032a06450a94042a781a721a764a56175b384957480a350a3a273827352732173975395439143605253715341a03150314031762132a0213084a743a782a721a7957487a375a3a07287a1a4715471a3715371437175417031) = box27686_31_gram3025_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x21b6b176b264b283b173b781b761b490b340b1756175b764b064b193b34264717621b49064756175b265b065b79475a390a3b593b493b08352732173605297315031762142a032a06450a94042a781a721a764a56175b384957480a350a3a273827352732173975395439143605253715341a03150314031762132a0213084a743a782a721a7957487a375a3a07287a1a4715471a3715371437175417031 box27686_31_gram3025_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x21b6b176b264b283b173b781b761b490b340b1756175b764b064b193b34264717621b49064756175b265b065b79475a390a3b593b493b08352732173605297315031762142a032a06450a94042a781a721a764a56175b384957480a350a3 box27686_31_gram3025_run32_eq (box27686_31_gram3025_run64_eq))

def box27686_31_gram3025 : Tree 12 := .close 79 0x21b6b176b264b283b173b781b761b490b340b1756175b764b064b193b34264717621b49064756175b265b065b79475a390a3b593b493b08352732173605297315031762142a032a06450a94042a781a721a764a56175b384957480a350a3a273827352732173975395439143605253715341a03150314031762132a0213084a743a782a721a7957487a375a3a07287a1a4715471a3715371437175417031
private theorem box27686_31_gram3025_checked : box27686_31_gram3025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3013_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3025_run (by decide +kernel)

def box27686_31_gram3013 : Tree 12 := .split 5 0x974061a543a754a1a471 1 7 (-41300402572187) box27686_31_gram3014 box27686_31_gram3025
private theorem box27686_31_gram3013_checked : box27686_31_gram3013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3012_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3013_run box27686_31_gram3013_left_eq box27686_31_gram3013_right_eq box27686_31_gram3014_checked box27686_31_gram3025_checked

private def box27686_31_gram3026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3012_right.bind (run row27686Orientation.signs 32 0x81b6b176617575a3b1939143b78186217621821043a781a721a76175b794b384b18491a371a321a380a3b193a2739143a471a371537143715341a031762132a0a9409740b3a884a743a782a721a761a587a375a371a321a387a154a173a1a471a371a031))).map Grid.toRows)
private def box27686_31_gram3026_run0 : Option (Grid 12) := box27686_31_gram3026_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3026_run0_eq : (box27686_31_gram3012_right.bind (run row27686Orientation.signs 32 0x81b6b176617575a3b1939143b78186217621821043a781a721a76175b794b384b18491a371a321a380a3b193a2739143a471a371537143715341a031762132a0a9409740b3a884a743a782a721a761a587a375a371a321a387a154a173a1a471a371a031)) = box27686_31_gram3026_run0 := by decide +kernel

private def box27686_31_gram3026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3026_run0.bind (run row27686Orientation.signs 18 0x81b6b176617575a3b1939143b78186217621821043a781a721a76175b794b384b18491a3))).map Grid.toRows)
private def box27686_31_gram3026_run32 : Option (Grid 12) := box27686_31_gram3026_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3026_run32_eq : (box27686_31_gram3026_run0.bind (run row27686Orientation.signs 18 0x81b6b176617575a3b1939143b78186217621821043a781a721a76175b794b384b18491a3)) = box27686_31_gram3026_run32 := by decide +kernel

private theorem box27686_31_gram3026_run : box27686_31_gram3012_right.bind (run row27686Orientation.signs 50 0x81b6b176617575a3b1939143b78186217621821043a781a721a76175b794b384b18491a371a321a380a3b193a2739143a471a371537143715341a031762132a0a9409740b3a884a743a782a721a761a587a375a371a321a387a154a173a1a471a371a031) = box27686_31_gram3026_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x81b6b176617575a3b1939143b78186217621821043a781a721a76175b794b384b18491a371a321a380a3b193a2739143a471a371537143715341a031762132a0a9409740b3a884a743a782a721a761a587a375a371a321a387a154a173a1a471a371a031 box27686_31_gram3026_run0_eq (box27686_31_gram3026_run32_eq)

def box27686_31_gram3026 : Tree 12 := .close 50 0x81b6b176617575a3b1939143b78186217621821043a781a721a76175b794b384b18491a371a321a380a3b193a2739143a471a371537143715341a031762132a0a9409740b3a884a743a782a721a761a587a375a371a321a387a154a173a1a471a371a031
private theorem box27686_31_gram3026_checked : box27686_31_gram3026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3012_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3026_run (by decide +kernel)

def box27686_31_gram3012 : Tree 12 := .split 22 0xa65376a2635232a0a2735273537132a075a3a273537132a075a3a2736372a03132102173a072a37170312130 1 10 (153676122173985) box27686_31_gram3013 box27686_31_gram3026
theorem box27686_31_gram3012_checked : box27686_31_gram3012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3011_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3012_run box27686_31_gram3012_left_eq box27686_31_gram3012_right_eq box27686_31_gram3013_checked box27686_31_gram3026_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
