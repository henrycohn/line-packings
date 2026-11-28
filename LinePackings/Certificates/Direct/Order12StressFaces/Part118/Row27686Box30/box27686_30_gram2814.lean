module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2813_left.bind (run row27686Orientation.signs 22 0x32a0a65376a26352a2735273537132a075a3a27363725371a0314031321043a775a32173a072a37170312130))).map Grid.toRows)
private def box27686_30_gram2814_run0 : Option (Grid 12) := box27686_30_gram2814_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2814_run0_eq : (box27686_30_gram2813_left.bind (run row27686Orientation.signs 22 0x32a0a65376a26352a2735273537132a075a3a27363725371a0314031321043a775a32173a072a37170312130)) = box27686_30_gram2814_run0 := by decide +kernel

private theorem box27686_30_gram2814_run : box27686_30_gram2813_left.bind (run row27686Orientation.signs 22 0x32a0a65376a26352a2735273537132a075a3a27363725371a0314031321043a775a32173a072a37170312130) = box27686_30_gram2814_run0 :=
  box27686_30_gram2814_run0_eq

private def box27686_30_gram2814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2814_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram2814_left : Option (Grid 12) := box27686_30_gram2814_leftRows.map Grid.ofRows
private theorem box27686_30_gram2814_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2814_run0 0 0 1 10 (153377337276481) false = box27686_30_gram2814_left := by decide +kernel

private def box27686_30_gram2814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2814_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram2814_right : Option (Grid 12) := box27686_30_gram2814_rightRows.map Grid.ofRows
private theorem box27686_30_gram2814_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2814_run0 0 0 1 10 (153377337276481) true = box27686_30_gram2814_right := by decide +kernel

private def box27686_30_gram2815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2814_left.bind (run row27686Orientation.signs 2 0x61a554a1))).map Grid.toRows)
private def box27686_30_gram2815_run0 : Option (Grid 12) := box27686_30_gram2815_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2815_run0_eq : (box27686_30_gram2814_left.bind (run row27686Orientation.signs 2 0x61a554a1)) = box27686_30_gram2815_run0 := by decide +kernel

private theorem box27686_30_gram2815_run : box27686_30_gram2814_left.bind (run row27686Orientation.signs 2 0x61a554a1) = box27686_30_gram2815_run0 :=
  box27686_30_gram2815_run0_eq

private def box27686_30_gram2815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2815_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2815_left : Option (Grid 12) := box27686_30_gram2815_leftRows.map Grid.ofRows
private theorem box27686_30_gram2815_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2815_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2815_left := by decide +kernel

private def box27686_30_gram2815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2815_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2815_right : Option (Grid 12) := box27686_30_gram2815_rightRows.map Grid.ofRows
private theorem box27686_30_gram2815_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2815_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2815_right := by decide +kernel

private theorem box27686_30_gram2816_run : box27686_30_gram2815_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2815_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2815_left

private def box27686_30_gram2816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2815_left 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2816_left : Option (Grid 12) := box27686_30_gram2816_leftRows.map Grid.ofRows
private theorem box27686_30_gram2816_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2815_left 0 0 3 7 (51137553204794) false = box27686_30_gram2816_left := by decide +kernel

private def box27686_30_gram2816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2815_left 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2816_right : Option (Grid 12) := box27686_30_gram2816_rightRows.map Grid.ofRows
private theorem box27686_30_gram2816_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2815_left 0 0 3 7 (51137553204794) true = box27686_30_gram2816_right := by decide +kernel

private def box27686_30_gram2817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2816_left.bind (run row27686Orientation.signs 10 0xb38484a78173217387a187a3a072a37143717031))).map Grid.toRows)
private def box27686_30_gram2817_run0 : Option (Grid 12) := box27686_30_gram2817_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2817_run0_eq : (box27686_30_gram2816_left.bind (run row27686Orientation.signs 10 0xb38484a78173217387a187a3a072a37143717031)) = box27686_30_gram2817_run0 := by decide +kernel

private theorem box27686_30_gram2817_run : box27686_30_gram2816_left.bind (run row27686Orientation.signs 10 0xb38484a78173217387a187a3a072a37143717031) = box27686_30_gram2817_run0 :=
  box27686_30_gram2817_run0_eq

private def box27686_30_gram2817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2817_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2817_left : Option (Grid 12) := box27686_30_gram2817_leftRows.map Grid.ofRows
private theorem box27686_30_gram2817_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2817_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2817_left := by decide +kernel

private def box27686_30_gram2817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2817_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2817_right : Option (Grid 12) := box27686_30_gram2817_rightRows.map Grid.ofRows
private theorem box27686_30_gram2817_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2817_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2817_right := by decide +kernel

private def box27686_30_gram2818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2817_left.bind (run row27686Orientation.signs 32 0x862132a09540914061a590a3a27382732173507382a1a62132a0a9408573a27381732173a0517051503191435371403132a043a761a59574507387a175a154a1a471a031a621))).map Grid.toRows)
private def box27686_30_gram2818_run0 : Option (Grid 12) := box27686_30_gram2818_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2818_run0_eq : (box27686_30_gram2817_left.bind (run row27686Orientation.signs 32 0x862132a09540914061a590a3a27382732173507382a1a62132a0a9408573a27381732173a0517051503191435371403132a043a761a59574507387a175a154a1a471a031a621)) = box27686_30_gram2818_run0 := by decide +kernel

private def box27686_30_gram2818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2818_run0.bind (run row27686Orientation.signs 3 0x862132a09540))).map Grid.toRows)
private def box27686_30_gram2818_run32 : Option (Grid 12) := box27686_30_gram2818_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2818_run32_eq : (box27686_30_gram2818_run0.bind (run row27686Orientation.signs 3 0x862132a09540)) = box27686_30_gram2818_run32 := by decide +kernel

private theorem box27686_30_gram2818_run : box27686_30_gram2817_left.bind (run row27686Orientation.signs 35 0x862132a09540914061a590a3a27382732173507382a1a62132a0a9408573a27381732173a0517051503191435371403132a043a761a59574507387a175a154a1a471a031a621) = box27686_30_gram2818_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x862132a09540914061a590a3a27382732173507382a1a62132a0a9408573a27381732173a0517051503191435371403132a043a761a59574507387a175a154a1a471a031a621 box27686_30_gram2818_run0_eq (box27686_30_gram2818_run32_eq)

private def box27686_30_gram2818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2818_run32 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2818_left : Option (Grid 12) := box27686_30_gram2818_leftRows.map Grid.ofRows
private theorem box27686_30_gram2818_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2818_run32 0 0 1 7 (-46305293228487) false = box27686_30_gram2818_left := by decide +kernel

private def box27686_30_gram2818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2818_run32 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2818_right : Option (Grid 12) := box27686_30_gram2818_rightRows.map Grid.ofRows
private theorem box27686_30_gram2818_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2818_run32 0 0 1 7 (-46305293228487) true = box27686_30_gram2818_right := by decide +kernel

private def box27686_30_gram2819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2818_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a29671537197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_30_gram2819_run0 : Option (Grid 12) := box27686_30_gram2819_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2819_run0_eq : (box27686_30_gram2818_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a29671537197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621)) = box27686_30_gram2819_run0 := by decide +kernel

private def box27686_30_gram2819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2819_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b6637598a2))).map Grid.toRows)
private def box27686_30_gram2819_run32 : Option (Grid 12) := box27686_30_gram2819_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2819_run32_eq : (box27686_30_gram2819_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b6637598a2)) = box27686_30_gram2819_run32 := by decide +kernel

private theorem box27686_30_gram2819_run : box27686_30_gram2818_left.bind (run row27686Orientation.signs 38 0x63b996b8b39898b6637598a29671537197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621) = box27686_30_gram2819_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b6637598a29671537197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621 box27686_30_gram2819_run0_eq (box27686_30_gram2819_run32_eq)

def box27686_30_gram2819 : Tree 12 := .close 38 0x63b996b8b39898b6637598a29671537197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621
private theorem box27686_30_gram2819_checked : box27686_30_gram2819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2818_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2819_run (by decide +kernel)

private def box27686_30_gram2820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2818_right.bind (run row27686Orientation.signs 30 0xb781b761762161b881b6b176b794b19381732173b162b78197318621762132a06175b38484a3b19321739143a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_30_gram2820_run0 : Option (Grid 12) := box27686_30_gram2820_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2820_run0_eq : (box27686_30_gram2818_right.bind (run row27686Orientation.signs 30 0xb781b761762161b881b6b176b794b19381732173b162b78197318621762132a06175b38484a3b19321739143a07287a175a1a471a371437170317621)) = box27686_30_gram2820_run0 := by decide +kernel

private theorem box27686_30_gram2820_run : box27686_30_gram2818_right.bind (run row27686Orientation.signs 30 0xb781b761762161b881b6b176b794b19381732173b162b78197318621762132a06175b38484a3b19321739143a07287a175a1a471a371437170317621) = box27686_30_gram2820_run0 :=
  box27686_30_gram2820_run0_eq

def box27686_30_gram2820 : Tree 12 := .close 30 0xb781b761762161b881b6b176b794b19381732173b162b78197318621762132a06175b38484a3b19321739143a07287a175a1a471a371437170317621
private theorem box27686_30_gram2820_checked : box27686_30_gram2820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2818_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2820_run (by decide +kernel)

def box27686_30_gram2818 : Tree 12 := .split 35 0x862132a09540914061a590a3a27382732173507382a1a62132a0a9408573a27381732173a0517051503191435371403132a043a761a59574507387a175a154a1a471a031a621 1 7 (-46305293228487) box27686_30_gram2819 box27686_30_gram2820
private theorem box27686_30_gram2818_checked : box27686_30_gram2818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2817_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2818_run box27686_30_gram2818_left_eq box27686_30_gram2818_right_eq box27686_30_gram2819_checked box27686_30_gram2820_checked

private def box27686_30_gram2821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2817_right.bind (run row27686Orientation.signs 32 0x81b6b176b173b781b761762161a5b175b193b573b781a621862121a761a5b794b384b18497a3b193a273827381732173914387a1a62132a0a94084a743a781a761a587a3a27387a175a1a471a371a031a621))).map Grid.toRows)
private def box27686_30_gram2821_run0 : Option (Grid 12) := box27686_30_gram2821_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2821_run0_eq : (box27686_30_gram2817_right.bind (run row27686Orientation.signs 32 0x81b6b176b173b781b761762161a5b175b193b573b781a621862121a761a5b794b384b18497a3b193a273827381732173914387a1a62132a0a94084a743a781a761a587a3a27387a175a1a471a371a031a621)) = box27686_30_gram2821_run0 := by decide +kernel

private def box27686_30_gram2821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2821_run0.bind (run row27686Orientation.signs 9 0x81b6b176b173b781b761762161a5b175b193))).map Grid.toRows)
private def box27686_30_gram2821_run32 : Option (Grid 12) := box27686_30_gram2821_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2821_run32_eq : (box27686_30_gram2821_run0.bind (run row27686Orientation.signs 9 0x81b6b176b173b781b761762161a5b175b193)) = box27686_30_gram2821_run32 := by decide +kernel

private theorem box27686_30_gram2821_run : box27686_30_gram2817_right.bind (run row27686Orientation.signs 41 0x81b6b176b173b781b761762161a5b175b193b573b781a621862121a761a5b794b384b18497a3b193a273827381732173914387a1a62132a0a94084a743a781a761a587a3a27387a175a1a471a371a031a621) = box27686_30_gram2821_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x81b6b176b173b781b761762161a5b175b193b573b781a621862121a761a5b794b384b18497a3b193a273827381732173914387a1a62132a0a94084a743a781a761a587a3a27387a175a1a471a371a031a621 box27686_30_gram2821_run0_eq (box27686_30_gram2821_run32_eq)

def box27686_30_gram2821 : Tree 12 := .close 41 0x81b6b176b173b781b761762161a5b175b193b573b781a621862121a761a5b794b384b18497a3b193a273827381732173914387a1a62132a0a94084a743a781a761a587a3a27387a175a1a471a371a031a621
private theorem box27686_30_gram2821_checked : box27686_30_gram2821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2817_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2821_run (by decide +kernel)

def box27686_30_gram2817 : Tree 12 := .split 10 0xb38484a78173217387a187a3a072a37143717031 1 10 (147763657034532) box27686_30_gram2818 box27686_30_gram2821
private theorem box27686_30_gram2817_checked : box27686_30_gram2817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2816_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2817_run box27686_30_gram2817_left_eq box27686_30_gram2817_right_eq box27686_30_gram2818_checked box27686_30_gram2821_checked

private def box27686_30_gram2822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2816_right.bind (run row27686Orientation.signs 5 0x87a3a072a37143717031))).map Grid.toRows)
private def box27686_30_gram2822_run0 : Option (Grid 12) := box27686_30_gram2822_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2822_run0_eq : (box27686_30_gram2816_right.bind (run row27686Orientation.signs 5 0x87a3a072a37143717031)) = box27686_30_gram2822_run0 := by decide +kernel

private theorem box27686_30_gram2822_run : box27686_30_gram2816_right.bind (run row27686Orientation.signs 5 0x87a3a072a37143717031) = box27686_30_gram2822_run0 :=
  box27686_30_gram2822_run0_eq

private def box27686_30_gram2822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2822_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2822_left : Option (Grid 12) := box27686_30_gram2822_leftRows.map Grid.ofRows
private theorem box27686_30_gram2822_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2822_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2822_left := by decide +kernel

private def box27686_30_gram2822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2822_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2822_right : Option (Grid 12) := box27686_30_gram2822_rightRows.map Grid.ofRows
private theorem box27686_30_gram2822_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2822_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2822_right := by decide +kernel

private def box27686_30_gram2823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2822_left.bind (run row27686Orientation.signs 32 0x862161a582a182732173a62132a0954061a590a3a2732173a62132a0a9408573a2738173217387a1a051503191435371403195748173507387a175a154a1a471))).map Grid.toRows)
private def box27686_30_gram2823_run0 : Option (Grid 12) := box27686_30_gram2823_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2823_run0_eq : (box27686_30_gram2822_left.bind (run row27686Orientation.signs 32 0x862161a582a182732173a62132a0954061a590a3a2732173a62132a0a9408573a2738173217387a1a051503191435371403195748173507387a175a154a1a471)) = box27686_30_gram2823_run0 := by decide +kernel

private theorem box27686_30_gram2823_run : box27686_30_gram2822_left.bind (run row27686Orientation.signs 32 0x862161a582a182732173a62132a0954061a590a3a2732173a62132a0a9408573a2738173217387a1a051503191435371403195748173507387a175a154a1a471) = box27686_30_gram2823_run0 :=
  box27686_30_gram2823_run0_eq

private def box27686_30_gram2823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2823_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2823_left : Option (Grid 12) := box27686_30_gram2823_leftRows.map Grid.ofRows
private theorem box27686_30_gram2823_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2823_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2823_left := by decide +kernel

private def box27686_30_gram2823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2823_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2823_right : Option (Grid 12) := box27686_30_gram2823_rightRows.map Grid.ofRows
private theorem box27686_30_gram2823_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2823_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2823_right := by decide +kernel

private def box27686_30_gram2824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2823_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a29671537197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_30_gram2824_run0 : Option (Grid 12) := box27686_30_gram2824_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2824_run0_eq : (box27686_30_gram2823_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a29671537197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621)) = box27686_30_gram2824_run0 := by decide +kernel

private def box27686_30_gram2824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2824_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375))).map Grid.toRows)
private def box27686_30_gram2824_run32 : Option (Grid 12) := box27686_30_gram2824_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2824_run32_eq : (box27686_30_gram2824_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375)) = box27686_30_gram2824_run32 := by decide +kernel

private theorem box27686_30_gram2824_run : box27686_30_gram2823_left.bind (run row27686Orientation.signs 37 0x63b996b8b39898b6637598a29671537197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621) = box27686_30_gram2824_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b6637598a29671537197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621 box27686_30_gram2824_run0_eq (box27686_30_gram2824_run32_eq)

def box27686_30_gram2824 : Tree 12 := .close 37 0x63b996b8b39898b6637598a29671537197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621
private theorem box27686_30_gram2824_checked : box27686_30_gram2824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2823_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2824_run (by decide +kernel)

private def box27686_30_gram2825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2823_right.bind (run row27686Orientation.signs 32 0xb162b132b281b371b26121a7b296b1766175b794b193a273827381732173b162b78196719731762192a032a021a76175b38484a3b1939143a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_30_gram2825_run0 : Option (Grid 12) := box27686_30_gram2825_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2825_run0_eq : (box27686_30_gram2823_right.bind (run row27686Orientation.signs 32 0xb162b132b281b371b26121a7b296b1766175b794b193a273827381732173b162b78196719731762192a032a021a76175b38484a3b1939143a07287a175a1a471a371437170317621)) = box27686_30_gram2825_run0 := by decide +kernel

private def box27686_30_gram2825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2825_run0.bind (run row27686Orientation.signs 4 0xb162b132b281b371))).map Grid.toRows)
private def box27686_30_gram2825_run32 : Option (Grid 12) := box27686_30_gram2825_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2825_run32_eq : (box27686_30_gram2825_run0.bind (run row27686Orientation.signs 4 0xb162b132b281b371)) = box27686_30_gram2825_run32 := by decide +kernel

private theorem box27686_30_gram2825_run : box27686_30_gram2823_right.bind (run row27686Orientation.signs 36 0xb162b132b281b371b26121a7b296b1766175b794b193a273827381732173b162b78196719731762192a032a021a76175b38484a3b1939143a07287a175a1a471a371437170317621) = box27686_30_gram2825_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb162b132b281b371b26121a7b296b1766175b794b193a273827381732173b162b78196719731762192a032a021a76175b38484a3b1939143a07287a175a1a471a371437170317621 box27686_30_gram2825_run0_eq (box27686_30_gram2825_run32_eq)

def box27686_30_gram2825 : Tree 12 := .close 36 0xb162b132b281b371b26121a7b296b1766175b794b193a273827381732173b162b78196719731762192a032a021a76175b38484a3b1939143a07287a175a1a471a371437170317621
private theorem box27686_30_gram2825_checked : box27686_30_gram2825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2823_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2825_run (by decide +kernel)

def box27686_30_gram2823 : Tree 12 := .split 32 0x862161a582a182732173a62132a0954061a590a3a2732173a62132a0a9408573a2738173217387a1a051503191435371403195748173507387a175a154a1a471 1 7 (-46305293228487) box27686_30_gram2824 box27686_30_gram2825
private theorem box27686_30_gram2823_checked : box27686_30_gram2823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2822_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2823_run box27686_30_gram2823_left_eq box27686_30_gram2823_right_eq box27686_30_gram2824_checked box27686_30_gram2825_checked

private def box27686_30_gram2826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2822_right.bind (run row27686Orientation.signs 32 0x81b6b176b173b781b7618621762121a761a5b175b193b781b571a62161a5b384b493b193a62184a7b794b384b18497a3a273827381732173914387a1b78132a0a94084a743a787a3a273817387a175a1a471a371a031))).map Grid.toRows)
private def box27686_30_gram2826_run0 : Option (Grid 12) := box27686_30_gram2826_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2826_run0_eq : (box27686_30_gram2822_right.bind (run row27686Orientation.signs 32 0x81b6b176b173b781b7618621762121a761a5b175b193b781b571a62161a5b384b493b193a62184a7b794b384b18497a3a273827381732173914387a1b78132a0a94084a743a787a3a273817387a175a1a471a371a031)) = box27686_30_gram2826_run0 := by decide +kernel

private def box27686_30_gram2826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2826_run0.bind (run row27686Orientation.signs 11 0x81b6b176b173b781b7618621762121a761a5b175b193))).map Grid.toRows)
private def box27686_30_gram2826_run32 : Option (Grid 12) := box27686_30_gram2826_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2826_run32_eq : (box27686_30_gram2826_run0.bind (run row27686Orientation.signs 11 0x81b6b176b173b781b7618621762121a761a5b175b193)) = box27686_30_gram2826_run32 := by decide +kernel

private theorem box27686_30_gram2826_run : box27686_30_gram2822_right.bind (run row27686Orientation.signs 43 0x81b6b176b173b781b7618621762121a761a5b175b193b781b571a62161a5b384b493b193a62184a7b794b384b18497a3a273827381732173914387a1b78132a0a94084a743a787a3a273817387a175a1a471a371a031) = box27686_30_gram2826_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x81b6b176b173b781b7618621762121a761a5b175b193b781b571a62161a5b384b493b193a62184a7b794b384b18497a3a273827381732173914387a1b78132a0a94084a743a787a3a273817387a175a1a471a371a031 box27686_30_gram2826_run0_eq (box27686_30_gram2826_run32_eq)

def box27686_30_gram2826 : Tree 12 := .close 43 0x81b6b176b173b781b7618621762121a761a5b175b193b781b571a62161a5b384b493b193a62184a7b794b384b18497a3a273827381732173914387a1b78132a0a94084a743a787a3a273817387a175a1a471a371a031
private theorem box27686_30_gram2826_checked : box27686_30_gram2826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2822_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2826_run (by decide +kernel)

def box27686_30_gram2822 : Tree 12 := .split 5 0x87a3a072a37143717031 1 10 (147763657034532) box27686_30_gram2823 box27686_30_gram2826
private theorem box27686_30_gram2822_checked : box27686_30_gram2822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2816_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2822_run box27686_30_gram2822_left_eq box27686_30_gram2822_right_eq box27686_30_gram2823_checked box27686_30_gram2826_checked

def box27686_30_gram2816 : Tree 12 := .split 0 0x0 3 7 (51137553204794) box27686_30_gram2817 box27686_30_gram2822
private theorem box27686_30_gram2816_checked : box27686_30_gram2816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2815_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2816_run box27686_30_gram2816_left_eq box27686_30_gram2816_right_eq box27686_30_gram2817_checked box27686_30_gram2822_checked

private def box27686_30_gram2827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2815_right.bind (run row27686Orientation.signs 32 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273b342763282a1b781b490964063b942a781a721a7b175b265b065b794957497a395a390a3b59352732173975363526052b781b57164715371503132a0a9409640954064756175b794b384957475a390a3b493b193b083a273527397536052b7816471537195415031762142a032a06450a94084a76175b384b18475a390a380a350a3a273527321739143605287a1537164515341a03150314031762132a0a940213084a743a781a721a787a375a3a07287a1a4715471a3715371437175417031))).map Grid.toRows)
private def box27686_30_gram2827_run0 : Option (Grid 12) := box27686_30_gram2827_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2827_run0_eq : (box27686_30_gram2815_right.bind (run row27686Orientation.signs 32 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273b342763282a1b781b490964063b942a781a721a7b175b265b065b794957497a395a390a3b59352732173975363526052b781b57164715371503132a0a9409640954064756175b794b384957475a390a3b493b193b083a273527397536052b7816471537195415031762142a032a06450a94084a76175b384b18475a390a380a350a3a273527321739143605287a1537164515341a03150314031762132a0a940213084a743a781a721a787a375a3a07287a1a4715471a3715371437175417031)) = box27686_30_gram2827_run0 := by decide +kernel

private def box27686_30_gram2827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2827_run0.bind (run row27686Orientation.signs 32 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273b342763282a1b781b490964063b942a781a721a7b175b265b065b794957497a395a390a3b59352732173975363526052b781b57164715371503132a0a9409640954064756175b794b384957475a390a3b493b193b083a273527397536052b7816471537195415031762142a032a06450a94084a76175b384b18475a390a380a3))).map Grid.toRows)
private def box27686_30_gram2827_run32 : Option (Grid 12) := box27686_30_gram2827_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2827_run32_eq : (box27686_30_gram2827_run0.bind (run row27686Orientation.signs 32 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273b342763282a1b781b490964063b942a781a721a7b175b265b065b794957497a395a390a3b59352732173975363526052b781b57164715371503132a0a9409640954064756175b794b384957475a390a3b493b193b083a273527397536052b7816471537195415031762142a032a06450a94084a76175b384b18475a390a380a3)) = box27686_30_gram2827_run32 := by decide +kernel

private def box27686_30_gram2827_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2827_run32.bind (run row27686Orientation.signs 32 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273b342763282a1b781b490964063b942a781a721a7b175b265b065b794957497a395a390a3b59352732173975363526052b781b57164715371503132a0a9409640))).map Grid.toRows)
private def box27686_30_gram2827_run64 : Option (Grid 12) := box27686_30_gram2827_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2827_run64_eq : (box27686_30_gram2827_run32.bind (run row27686Orientation.signs 32 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273b342763282a1b781b490964063b942a781a721a7b175b265b065b794957497a395a390a3b59352732173975363526052b781b57164715371503132a0a9409640)) = box27686_30_gram2827_run64 := by decide +kernel

private def box27686_30_gram2827_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2827_run64.bind (run row27686Orientation.signs 24 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273))).map Grid.toRows)
private def box27686_30_gram2827_run96 : Option (Grid 12) := box27686_30_gram2827_run96Rows.map Grid.ofRows
private theorem box27686_30_gram2827_run96_eq : (box27686_30_gram2827_run64.bind (run row27686Orientation.signs 24 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273)) = box27686_30_gram2827_run96 := by decide +kernel

private theorem box27686_30_gram2827_run : box27686_30_gram2815_right.bind (run row27686Orientation.signs 120 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273b342763282a1b781b490964063b942a781a721a7b175b265b065b794957497a395a390a3b59352732173975363526052b781b57164715371503132a0a9409640954064756175b794b384957475a390a3b493b193b083a273527397536052b7816471537195415031762142a032a06450a94084a76175b384b18475a390a380a350a3a273527321739143605287a1537164515341a03150314031762132a0a940213084a743a781a721a787a375a3a07287a1a4715471a3715371437175417031) = box27686_30_gram2827_run96 :=
  run_from_eq row27686Orientation.signs 32 88 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273b342763282a1b781b490964063b942a781a721a7b175b265b065b794957497a395a390a3b59352732173975363526052b781b57164715371503132a0a9409640954064756175b794b384957475a390a3b493b193b083a273527397536052b7816471537195415031762142a032a06450a94084a76175b384b18475a390a380a350a3a273527321739143605287a1537164515341a03150314031762132a0a940213084a743a781a721a787a375a3a07287a1a4715471a3715371437175417031 box27686_30_gram2827_run0_eq (run_from_eq row27686Orientation.signs 32 56 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273b342763282a1b781b490964063b942a781a721a7b175b265b065b794957497a395a390a3b59352732173975363526052b781b57164715371503132a0a9409640954064756175b794b384957475a390a3b493b193b083a273527397536052b7816471537195415031762142a032a06450a94084a76175b384b18475a390a380a3 box27686_30_gram2827_run32_eq (run_from_eq row27686Orientation.signs 32 24 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273b342763282a1b781b490964063b942a781a721a7b175b265b065b794957497a395a390a3b59352732173975363526052b781b57164715371503132a0a9409640 box27686_30_gram2827_run64_eq (box27686_30_gram2827_run96_eq)))

def box27686_30_gram2827 : Tree 12 := .close 120 0xb763b753b562b3626352b3427632b781b281b26163b921a752b6b176b3756175b765b265b764b593b193b283a2738273b342763282a1b781b490964063b942a781a721a7b175b265b065b794957497a395a390a3b59352732173975363526052b781b57164715371503132a0a9409640954064756175b794b384957475a390a3b493b193b083a273527397536052b7816471537195415031762142a032a06450a94084a76175b384b18475a390a380a350a3a273527321739143605287a1537164515341a03150314031762132a0a940213084a743a781a721a787a375a3a07287a1a4715471a3715371437175417031
private theorem box27686_30_gram2827_checked : box27686_30_gram2827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2815_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2827_run (by decide +kernel)

def box27686_30_gram2815 : Tree 12 := .split 2 0x61a554a1 1 7 (-40828986136859) box27686_30_gram2816 box27686_30_gram2827
private theorem box27686_30_gram2815_checked : box27686_30_gram2815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2814_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2815_run box27686_30_gram2815_left_eq box27686_30_gram2815_right_eq box27686_30_gram2816_checked box27686_30_gram2827_checked

private def box27686_30_gram2828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2814_right.bind (run row27686Orientation.signs 32 0x816286b182a1821086b921a798b681b6b17661a5b17596a321a380a3b193a2739143a132b781a031a62186217621a321632132a0a9409840821084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a3b193a273827380739143a07287a182a1a471a37153714371a03170314031762132a0a940b3a884a743a781a721a761a5a67587a371a321a3a27387a1a471a371a031))).map Grid.toRows)
private def box27686_30_gram2828_run0 : Option (Grid 12) := box27686_30_gram2828_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2828_run0_eq : (box27686_30_gram2814_right.bind (run row27686Orientation.signs 32 0x816286b182a1821086b921a798b681b6b17661a5b17596a321a380a3b193a2739143a132b781a031a62186217621a321632132a0a9409840821084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a3b193a273827380739143a07287a182a1a471a37153714371a03170314031762132a0a940b3a884a743a781a721a761a5a67587a371a321a3a27387a1a471a371a031)) = box27686_30_gram2828_run0 := by decide +kernel

private def box27686_30_gram2828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2828_run0.bind (run row27686Orientation.signs 32 0x816286b182a1821086b921a798b681b6b17661a5b17596a321a380a3b193a2739143a132b781a031a62186217621a321632132a0a9409840821084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a3b193))).map Grid.toRows)
private def box27686_30_gram2828_run32 : Option (Grid 12) := box27686_30_gram2828_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2828_run32_eq : (box27686_30_gram2828_run0.bind (run row27686Orientation.signs 32 0x816286b182a1821086b921a798b681b6b17661a5b17596a321a380a3b193a2739143a132b781a031a62186217621a321632132a0a9409840821084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a3b193)) = box27686_30_gram2828_run32 := by decide +kernel

private def box27686_30_gram2828_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2828_run32.bind (run row27686Orientation.signs 14 0x816286b182a1821086b921a798b681b6b17661a5b17596a321a380a3))).map Grid.toRows)
private def box27686_30_gram2828_run64 : Option (Grid 12) := box27686_30_gram2828_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2828_run64_eq : (box27686_30_gram2828_run32.bind (run row27686Orientation.signs 14 0x816286b182a1821086b921a798b681b6b17661a5b17596a321a380a3)) = box27686_30_gram2828_run64 := by decide +kernel

private theorem box27686_30_gram2828_run : box27686_30_gram2814_right.bind (run row27686Orientation.signs 78 0x816286b182a1821086b921a798b681b6b17661a5b17596a321a380a3b193a2739143a132b781a031a62186217621a321632132a0a9409840821084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a3b193a273827380739143a07287a182a1a471a37153714371a03170314031762132a0a940b3a884a743a781a721a761a5a67587a371a321a3a27387a1a471a371a031) = box27686_30_gram2828_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x816286b182a1821086b921a798b681b6b17661a5b17596a321a380a3b193a2739143a132b781a031a62186217621a321632132a0a9409840821084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a3b193a273827380739143a07287a182a1a471a37153714371a03170314031762132a0a940b3a884a743a781a721a761a5a67587a371a321a3a27387a1a471a371a031 box27686_30_gram2828_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x816286b182a1821086b921a798b681b6b17661a5b17596a321a380a3b193a2739143a132b781a031a62186217621a321632132a0a9409840821084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a3b193 box27686_30_gram2828_run32_eq (box27686_30_gram2828_run64_eq))

def box27686_30_gram2828 : Tree 12 := .close 78 0x816286b182a1821086b921a798b681b6b17661a5b17596a321a380a3b193a2739143a132b781a031a62186217621a321632132a0a9409840821084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a3b193a273827380739143a07287a182a1a471a37153714371a03170314031762132a0a940b3a884a743a781a721a761a5a67587a371a321a3a27387a1a471a371a031
private theorem box27686_30_gram2828_checked : box27686_30_gram2828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2814_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2828_run (by decide +kernel)

def box27686_30_gram2814 : Tree 12 := .split 22 0x32a0a65376a26352a2735273537132a075a3a27363725371a0314031321043a775a32173a072a37170312130 1 10 (153377337276481) box27686_30_gram2815 box27686_30_gram2828
theorem box27686_30_gram2814_checked : box27686_30_gram2814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2813_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2814_run box27686_30_gram2814_left_eq box27686_30_gram2814_right_eq box27686_30_gram2815_checked box27686_30_gram2828_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
