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
private def box27686_29_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram916_right.bind (run row27686Orientation.signs 6 0x973132709143637143717031))).map Grid.toRows)
private def box27686_29_gram926_run0 : Option (Grid 12) := box27686_29_gram926_run0Rows.map Grid.ofRows
private theorem box27686_29_gram926_run0_eq : (box27686_29_gram916_right.bind (run row27686Orientation.signs 6 0x973132709143637143717031)) = box27686_29_gram926_run0 := by decide +kernel

private theorem box27686_29_gram926_run : box27686_29_gram916_right.bind (run row27686Orientation.signs 6 0x973132709143637143717031) = box27686_29_gram926_run0 :=
  box27686_29_gram926_run0_eq

private def box27686_29_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram926_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram926_left : Option (Grid 12) := box27686_29_gram926_leftRows.map Grid.ofRows
private theorem box27686_29_gram926_left_eq : splitChild? row27686Orientation.signs box27686_29_gram926_run0 0 0 1 10 (130234901195555) false = box27686_29_gram926_left := by decide +kernel

private def box27686_29_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram926_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram926_right : Option (Grid 12) := box27686_29_gram926_rightRows.map Grid.ofRows
private theorem box27686_29_gram926_right_eq : splitChild? row27686Orientation.signs box27686_29_gram926_run0 0 0 1 10 (130234901195555) true = box27686_29_gram926_right := by decide +kernel

private def box27686_29_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram926_left.bind (run row27686Orientation.signs 30 0x705150737051a940632084935073605287a18471a05170515031981087a352738173a0738073507354715371a34184a7a67587a387a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram927_run0 : Option (Grid 12) := box27686_29_gram927_run0Rows.map Grid.ofRows
private theorem box27686_29_gram927_run0_eq : (box27686_29_gram926_left.bind (run row27686Orientation.signs 30 0x705150737051a940632084935073605287a18471a05170515031981087a352738173a0738073507354715371a34184a7a67587a387a175a1a471a371)) = box27686_29_gram927_run0 := by decide +kernel

private theorem box27686_29_gram927_run : box27686_29_gram926_left.bind (run row27686Orientation.signs 30 0x705150737051a940632084935073605287a18471a05170515031981087a352738173a0738073507354715371a34184a7a67587a387a175a1a471a371) = box27686_29_gram927_run0 :=
  box27686_29_gram927_run0_eq

private def box27686_29_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram927_run0 0 0 3 7 (15508197612838) false).map Grid.toRows)
private def box27686_29_gram927_left : Option (Grid 12) := box27686_29_gram927_leftRows.map Grid.ofRows
private theorem box27686_29_gram927_left_eq : splitChild? row27686Orientation.signs box27686_29_gram927_run0 0 0 3 7 (15508197612838) false = box27686_29_gram927_left := by decide +kernel

private def box27686_29_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram927_run0 0 0 3 7 (15508197612838) true).map Grid.toRows)
private def box27686_29_gram927_right : Option (Grid 12) := box27686_29_gram927_rightRows.map Grid.ofRows
private theorem box27686_29_gram927_right_eq : splitChild? row27686Orientation.signs box27686_29_gram927_run0 0 0 3 7 (15508197612838) true = box27686_29_gram927_right := by decide +kernel

private def box27686_29_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram927_left.bind (run row27686Orientation.signs 32 0x9174915454939753956296b8862192a0984086b996b861a596a392a3a273827381738073a653635296718471874186213270a940984097409540914061a587a390a3a9838273527381732173a0738073a65376536352847170518741a34140313270a94087a390a38493a98352738173a07350739143a37153714371703132709840))).map Grid.toRows)
private def box27686_29_gram928_run0 : Option (Grid 12) := box27686_29_gram928_run0Rows.map Grid.ofRows
private theorem box27686_29_gram928_run0_eq : (box27686_29_gram927_left.bind (run row27686Orientation.signs 32 0x9174915454939753956296b8862192a0984086b996b861a596a392a3a273827381738073a653635296718471874186213270a940984097409540914061a587a390a3a9838273527381732173a0738073a65376536352847170518741a34140313270a94087a390a38493a98352738173a07350739143a37153714371703132709840)) = box27686_29_gram928_run0 := by decide +kernel

private def box27686_29_gram928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram928_run0.bind (run row27686Orientation.signs 32 0x9174915454939753956296b8862192a0984086b996b861a596a392a3a273827381738073a653635296718471874186213270a940984097409540914061a587a390a3))).map Grid.toRows)
private def box27686_29_gram928_run32 : Option (Grid 12) := box27686_29_gram928_run32Rows.map Grid.ofRows
private theorem box27686_29_gram928_run32_eq : (box27686_29_gram928_run0.bind (run row27686Orientation.signs 32 0x9174915454939753956296b8862192a0984086b996b861a596a392a3a273827381738073a653635296718471874186213270a940984097409540914061a587a390a3)) = box27686_29_gram928_run32 := by decide +kernel

private def box27686_29_gram928_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram928_run32.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_29_gram928_run64 : Option (Grid 12) := box27686_29_gram928_run64Rows.map Grid.ofRows
private theorem box27686_29_gram928_run64_eq : (box27686_29_gram928_run32.bind (run row27686Orientation.signs 1 0x9174)) = box27686_29_gram928_run64 := by decide +kernel

private theorem box27686_29_gram928_run : box27686_29_gram927_left.bind (run row27686Orientation.signs 65 0x9174915454939753956296b8862192a0984086b996b861a596a392a3a273827381738073a653635296718471874186213270a940984097409540914061a587a390a3a9838273527381732173a0738073a65376536352847170518741a34140313270a94087a390a38493a98352738173a07350739143a37153714371703132709840) = box27686_29_gram928_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x9174915454939753956296b8862192a0984086b996b861a596a392a3a273827381738073a653635296718471874186213270a940984097409540914061a587a390a3a9838273527381732173a0738073a65376536352847170518741a34140313270a94087a390a38493a98352738173a07350739143a37153714371703132709840 box27686_29_gram928_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x9174915454939753956296b8862192a0984086b996b861a596a392a3a273827381738073a653635296718471874186213270a940984097409540914061a587a390a3 box27686_29_gram928_run32_eq (box27686_29_gram928_run64_eq))

def box27686_29_gram928 : Tree 12 := .close 65 0x9174915454939753956296b8862192a0984086b996b861a596a392a3a273827381738073a653635296718471874186213270a940984097409540914061a587a390a3a9838273527381732173a0738073a65376536352847170518741a34140313270a94087a390a38493a98352738173a07350739143a37153714371703132709840
private theorem box27686_29_gram928_checked : box27686_29_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram927_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram928_run (by decide +kernel)

private def box27686_29_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram927_right.bind (run row27686Orientation.signs 32 0x218686a561a52165a693857382735273817361826352826187413270a94086b996b861a598a396a390a398738273527381732173a0736352967170518741a62186213270a940974061a590a3a2738273527381732173a0735073a653765363527051874140313270a94087a390a38493a98352738173a0735073a371637153714371703132709840))).map Grid.toRows)
private def box27686_29_gram929_run0 : Option (Grid 12) := box27686_29_gram929_run0Rows.map Grid.ofRows
private theorem box27686_29_gram929_run0_eq : (box27686_29_gram927_right.bind (run row27686Orientation.signs 32 0x218686a561a52165a693857382735273817361826352826187413270a94086b996b861a598a396a390a398738273527381732173a0736352967170518741a62186213270a940974061a590a3a2738273527381732173a0735073a653765363527051874140313270a94087a390a38493a98352738173a0735073a371637153714371703132709840)) = box27686_29_gram929_run0 := by decide +kernel

private def box27686_29_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram929_run0.bind (run row27686Orientation.signs 32 0x218686a561a52165a693857382735273817361826352826187413270a94086b996b861a598a396a390a398738273527381732173a0736352967170518741a62186213270a9409740))).map Grid.toRows)
private def box27686_29_gram929_run32 : Option (Grid 12) := box27686_29_gram929_run32Rows.map Grid.ofRows
private theorem box27686_29_gram929_run32_eq : (box27686_29_gram929_run0.bind (run row27686Orientation.signs 32 0x218686a561a52165a693857382735273817361826352826187413270a94086b996b861a598a396a390a398738273527381732173a0736352967170518741a62186213270a9409740)) = box27686_29_gram929_run32 := by decide +kernel

private def box27686_29_gram929_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram929_run32.bind (run row27686Orientation.signs 4 0x218686a561a52165))).map Grid.toRows)
private def box27686_29_gram929_run64 : Option (Grid 12) := box27686_29_gram929_run64Rows.map Grid.ofRows
private theorem box27686_29_gram929_run64_eq : (box27686_29_gram929_run32.bind (run row27686Orientation.signs 4 0x218686a561a52165)) = box27686_29_gram929_run64 := by decide +kernel

private theorem box27686_29_gram929_run : box27686_29_gram927_right.bind (run row27686Orientation.signs 68 0x218686a561a52165a693857382735273817361826352826187413270a94086b996b861a598a396a390a398738273527381732173a0736352967170518741a62186213270a940974061a590a3a2738273527381732173a0735073a653765363527051874140313270a94087a390a38493a98352738173a0735073a371637153714371703132709840) = box27686_29_gram929_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x218686a561a52165a693857382735273817361826352826187413270a94086b996b861a598a396a390a398738273527381732173a0736352967170518741a62186213270a940974061a590a3a2738273527381732173a0735073a653765363527051874140313270a94087a390a38493a98352738173a0735073a371637153714371703132709840 box27686_29_gram929_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x218686a561a52165a693857382735273817361826352826187413270a94086b996b861a598a396a390a398738273527381732173a0736352967170518741a62186213270a9409740 box27686_29_gram929_run32_eq (box27686_29_gram929_run64_eq))

def box27686_29_gram929 : Tree 12 := .close 68 0x218686a561a52165a693857382735273817361826352826187413270a94086b996b861a598a396a390a398738273527381732173a0736352967170518741a62186213270a940974061a590a3a2738273527381732173a0735073a653765363527051874140313270a94087a390a38493a98352738173a0735073a371637153714371703132709840
private theorem box27686_29_gram929_checked : box27686_29_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram927_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram929_run (by decide +kernel)

def box27686_29_gram927 : Tree 12 := .split 30 0x705150737051a940632084935073605287a18471a05170515031981087a352738173a0738073507354715371a34184a7a67587a387a175a1a471a371 3 7 (15508197612838) box27686_29_gram928 box27686_29_gram929
private theorem box27686_29_gram927_checked : box27686_29_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram926_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram927_run box27686_29_gram927_left_eq box27686_29_gram927_right_eq box27686_29_gram928_checked box27686_29_gram929_checked

private def box27686_29_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram926_right.bind (run row27686Orientation.signs 13 0x632060528471503152735371a34184a787a387a175a1a471a341))).map Grid.toRows)
private def box27686_29_gram930_run0 : Option (Grid 12) := box27686_29_gram930_run0Rows.map Grid.ofRows
private theorem box27686_29_gram930_run0_eq : (box27686_29_gram926_right.bind (run row27686Orientation.signs 13 0x632060528471503152735371a34184a787a387a175a1a471a341)) = box27686_29_gram930_run0 := by decide +kernel

private theorem box27686_29_gram930_run : box27686_29_gram926_right.bind (run row27686Orientation.signs 13 0x632060528471503152735371a34184a787a387a175a1a471a341) = box27686_29_gram930_run0 :=
  box27686_29_gram930_run0_eq

private def box27686_29_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram930_run0 0 0 3 7 (15508197612838) false).map Grid.toRows)
private def box27686_29_gram930_left : Option (Grid 12) := box27686_29_gram930_leftRows.map Grid.ofRows
private theorem box27686_29_gram930_left_eq : splitChild? row27686Orientation.signs box27686_29_gram930_run0 0 0 3 7 (15508197612838) false = box27686_29_gram930_left := by decide +kernel

private def box27686_29_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram930_run0 0 0 3 7 (15508197612838) true).map Grid.toRows)
private def box27686_29_gram930_right : Option (Grid 12) := box27686_29_gram930_rightRows.map Grid.ofRows
private theorem box27686_29_gram930_right_eq : splitChild? row27686Orientation.signs box27686_29_gram930_run0 0 0 3 7 (15508197612838) true = box27686_29_gram930_right := by decide +kernel

private def box27686_29_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram930_left.bind (run row27686Orientation.signs 31 0x61a5a62161a5a62161a5a62161a5a621a94061a582a1a621984061a587a3a27382732173a0738073a65363528471a3414031327087a3a371537143717031))).map Grid.toRows)
private def box27686_29_gram931_run0 : Option (Grid 12) := box27686_29_gram931_run0Rows.map Grid.ofRows
private theorem box27686_29_gram931_run0_eq : (box27686_29_gram930_left.bind (run row27686Orientation.signs 31 0x61a5a62161a5a62161a5a62161a5a621a94061a582a1a621984061a587a3a27382732173a0738073a65363528471a3414031327087a3a371537143717031)) = box27686_29_gram931_run0 := by decide +kernel

private theorem box27686_29_gram931_run : box27686_29_gram930_left.bind (run row27686Orientation.signs 31 0x61a5a62161a5a62161a5a62161a5a621a94061a582a1a621984061a587a3a27382732173a0738073a65363528471a3414031327087a3a371537143717031) = box27686_29_gram931_run0 :=
  box27686_29_gram931_run0_eq

private def box27686_29_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram931_run0 0 0 1 7 (-79952770717216) false).map Grid.toRows)
private def box27686_29_gram931_left : Option (Grid 12) := box27686_29_gram931_leftRows.map Grid.ofRows
private theorem box27686_29_gram931_left_eq : splitChild? row27686Orientation.signs box27686_29_gram931_run0 0 0 1 7 (-79952770717216) false = box27686_29_gram931_left := by decide +kernel

private def box27686_29_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram931_run0 0 0 1 7 (-79952770717216) true).map Grid.toRows)
private def box27686_29_gram931_right : Option (Grid 12) := box27686_29_gram931_rightRows.map Grid.ofRows
private theorem box27686_29_gram931_right_eq : splitChild? row27686Orientation.signs box27686_29_gram931_run0 0 0 1 7 (-79952770717216) true = box27686_29_gram931_right := by decide +kernel

private def box27686_29_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram931_left.bind (run row27686Orientation.signs 32 0x216561828132826186b996b861a5987382735273817321739652967195715371a6218621762192a082703270a9409740914061a587a392a390a380a3a983a273527381732173a07380737653914375a1a471a371537143717031a621))).map Grid.toRows)
private def box27686_29_gram932_run0 : Option (Grid 12) := box27686_29_gram932_run0Rows.map Grid.ofRows
private theorem box27686_29_gram932_run0_eq : (box27686_29_gram931_left.bind (run row27686Orientation.signs 32 0x216561828132826186b996b861a5987382735273817321739652967195715371a6218621762192a082703270a9409740914061a587a392a390a380a3a983a273527381732173a07380737653914375a1a471a371537143717031a621)) = box27686_29_gram932_run0 := by decide +kernel

private def box27686_29_gram932_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram932_run0.bind (run row27686Orientation.signs 14 0x216561828132826186b996b861a59873827352738173217396529671))).map Grid.toRows)
private def box27686_29_gram932_run32 : Option (Grid 12) := box27686_29_gram932_run32Rows.map Grid.ofRows
private theorem box27686_29_gram932_run32_eq : (box27686_29_gram932_run0.bind (run row27686Orientation.signs 14 0x216561828132826186b996b861a59873827352738173217396529671)) = box27686_29_gram932_run32 := by decide +kernel

private theorem box27686_29_gram932_run : box27686_29_gram931_left.bind (run row27686Orientation.signs 46 0x216561828132826186b996b861a5987382735273817321739652967195715371a6218621762192a082703270a9409740914061a587a392a390a380a3a983a273527381732173a07380737653914375a1a471a371537143717031a621) = box27686_29_gram932_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x216561828132826186b996b861a5987382735273817321739652967195715371a6218621762192a082703270a9409740914061a587a392a390a380a3a983a273527381732173a07380737653914375a1a471a371537143717031a621 box27686_29_gram932_run0_eq (box27686_29_gram932_run32_eq)

def box27686_29_gram932 : Tree 12 := .close 46 0x216561828132826186b996b861a5987382735273817321739652967195715371a6218621762192a082703270a9409740914061a587a392a390a380a3a983a273527381732173a07380737653914375a1a471a371537143717031a621
private theorem box27686_29_gram932_checked : box27686_29_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram931_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram932_run (by decide +kernel)

private def box27686_29_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram931_right.bind (run row27686Orientation.signs 32 0x98b698739652862192a0a9409740954086b961a592a390a39873a2738273527381732173a07382a19671957154717051973150314031a62176213270a9409840974087a32173a073507376539143904375a1a371537143717031))).map Grid.toRows)
private def box27686_29_gram933_run0 : Option (Grid 12) := box27686_29_gram933_run0Rows.map Grid.ofRows
private theorem box27686_29_gram933_run0_eq : (box27686_29_gram931_right.bind (run row27686Orientation.signs 32 0x98b698739652862192a0a9409740954086b961a592a390a39873a2738273527381732173a07382a19671957154717051973150314031a62176213270a9409840974087a32173a073507376539143904375a1a371537143717031)) = box27686_29_gram933_run0 := by decide +kernel

private def box27686_29_gram933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram933_run0.bind (run row27686Orientation.signs 13 0x98b698739652862192a0a9409740954086b961a592a390a39873))).map Grid.toRows)
private def box27686_29_gram933_run32 : Option (Grid 12) := box27686_29_gram933_run32Rows.map Grid.ofRows
private theorem box27686_29_gram933_run32_eq : (box27686_29_gram933_run0.bind (run row27686Orientation.signs 13 0x98b698739652862192a0a9409740954086b961a592a390a39873)) = box27686_29_gram933_run32 := by decide +kernel

private theorem box27686_29_gram933_run : box27686_29_gram931_right.bind (run row27686Orientation.signs 45 0x98b698739652862192a0a9409740954086b961a592a390a39873a2738273527381732173a07382a19671957154717051973150314031a62176213270a9409840974087a32173a073507376539143904375a1a371537143717031) = box27686_29_gram933_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b698739652862192a0a9409740954086b961a592a390a39873a2738273527381732173a07382a19671957154717051973150314031a62176213270a9409840974087a32173a073507376539143904375a1a371537143717031 box27686_29_gram933_run0_eq (box27686_29_gram933_run32_eq)

def box27686_29_gram933 : Tree 12 := .close 45 0x98b698739652862192a0a9409740954086b961a592a390a39873a2738273527381732173a07382a19671957154717051973150314031a62176213270a9409840974087a32173a073507376539143904375a1a371537143717031
private theorem box27686_29_gram933_checked : box27686_29_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram931_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram933_run (by decide +kernel)

def box27686_29_gram931 : Tree 12 := .split 31 0x61a5a62161a5a62161a5a62161a5a621a94061a582a1a621984061a587a3a27382732173a0738073a65363528471a3414031327087a3a371537143717031 1 7 (-79952770717216) box27686_29_gram932 box27686_29_gram933
private theorem box27686_29_gram931_checked : box27686_29_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram930_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram931_run box27686_29_gram931_left_eq box27686_29_gram931_right_eq box27686_29_gram932_checked box27686_29_gram933_checked

private def box27686_29_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram930_right.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a62161a5a621a9409740914061a590a3a9839873a621a9409840974061a590a38493a983a273827321738073a65363528471a05140313270a940984087a3a073807350739143a37143717031))).map Grid.toRows)
private def box27686_29_gram934_run0 : Option (Grid 12) := box27686_29_gram934_run0Rows.map Grid.ofRows
private theorem box27686_29_gram934_run0_eq : (box27686_29_gram930_right.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a62161a5a621a9409740914061a590a3a9839873a621a9409840974061a590a38493a983a273827321738073a65363528471a05140313270a940984087a3a073807350739143a37143717031)) = box27686_29_gram934_run0 := by decide +kernel

private def box27686_29_gram934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram934_run0.bind (run row27686Orientation.signs 12 0x61a576a2a62161a5a62161a5a62161a5a621a94097409140))).map Grid.toRows)
private def box27686_29_gram934_run32 : Option (Grid 12) := box27686_29_gram934_run32Rows.map Grid.ofRows
private theorem box27686_29_gram934_run32_eq : (box27686_29_gram934_run0.bind (run row27686Orientation.signs 12 0x61a576a2a62161a5a62161a5a62161a5a621a94097409140)) = box27686_29_gram934_run32 := by decide +kernel

private theorem box27686_29_gram934_run : box27686_29_gram930_right.bind (run row27686Orientation.signs 44 0x61a576a2a62161a5a62161a5a62161a5a621a9409740914061a590a3a9839873a621a9409840974061a590a38493a983a273827321738073a65363528471a05140313270a940984087a3a073807350739143a37143717031) = box27686_29_gram934_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a576a2a62161a5a62161a5a62161a5a621a9409740914061a590a3a9839873a621a9409840974061a590a38493a983a273827321738073a65363528471a05140313270a940984087a3a073807350739143a37143717031 box27686_29_gram934_run0_eq (box27686_29_gram934_run32_eq)

private def box27686_29_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram934_run32 0 0 1 7 (-79952770717216) false).map Grid.toRows)
private def box27686_29_gram934_left : Option (Grid 12) := box27686_29_gram934_leftRows.map Grid.ofRows
private theorem box27686_29_gram934_left_eq : splitChild? row27686Orientation.signs box27686_29_gram934_run32 0 0 1 7 (-79952770717216) false = box27686_29_gram934_left := by decide +kernel

private def box27686_29_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram934_run32 0 0 1 7 (-79952770717216) true).map Grid.toRows)
private def box27686_29_gram934_right : Option (Grid 12) := box27686_29_gram934_rightRows.map Grid.ofRows
private theorem box27686_29_gram934_right_eq : splitChild? row27686Orientation.signs box27686_29_gram934_run32 0 0 1 7 (-79952770717216) true = box27686_29_gram934_right := by decide +kernel

private def box27686_29_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram934_left.bind (run row27686Orientation.signs 32 0x862186b996b861a5987382738173217396718741a6218621762182703270974086b984a796a587a390a380a38493a9832173a0739543914396719571a4715471a3715371437197317031a621))).map Grid.toRows)
private def box27686_29_gram935_run0 : Option (Grid 12) := box27686_29_gram935_run0Rows.map Grid.ofRows
private theorem box27686_29_gram935_run0_eq : (box27686_29_gram934_left.bind (run row27686Orientation.signs 32 0x862186b996b861a5987382738173217396718741a6218621762182703270974086b984a796a587a390a380a38493a9832173a0739543914396719571a4715471a3715371437197317031a621)) = box27686_29_gram935_run0 := by decide +kernel

private def box27686_29_gram935_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram935_run0.bind (run row27686Orientation.signs 6 0x862186b996b861a598738273))).map Grid.toRows)
private def box27686_29_gram935_run32 : Option (Grid 12) := box27686_29_gram935_run32Rows.map Grid.ofRows
private theorem box27686_29_gram935_run32_eq : (box27686_29_gram935_run0.bind (run row27686Orientation.signs 6 0x862186b996b861a598738273)) = box27686_29_gram935_run32 := by decide +kernel

private theorem box27686_29_gram935_run : box27686_29_gram934_left.bind (run row27686Orientation.signs 38 0x862186b996b861a5987382738173217396718741a6218621762182703270974086b984a796a587a390a380a38493a9832173a0739543914396719571a4715471a3715371437197317031a621) = box27686_29_gram935_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x862186b996b861a5987382738173217396718741a6218621762182703270974086b984a796a587a390a380a38493a9832173a0739543914396719571a4715471a3715371437197317031a621 box27686_29_gram935_run0_eq (box27686_29_gram935_run32_eq)

def box27686_29_gram935 : Tree 12 := .close 38 0x862186b996b861a5987382738173217396718741a6218621762182703270974086b984a796a587a390a380a38493a9832173a0739543914396719571a4715471a3715371437197317031a621
private theorem box27686_29_gram935_checked : box27686_29_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram934_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram935_run (by decide +kernel)

private def box27686_29_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram934_right.bind (run row27686Orientation.signs 30 0x81628132826186b996b861a5987382738173217396719741a621862176213270974086b961a587a381732173914387a19671a37143717031a6217621))).map Grid.toRows)
private def box27686_29_gram936_run0 : Option (Grid 12) := box27686_29_gram936_run0Rows.map Grid.ofRows
private theorem box27686_29_gram936_run0_eq : (box27686_29_gram934_right.bind (run row27686Orientation.signs 30 0x81628132826186b996b861a5987382738173217396719741a621862176213270974086b961a587a381732173914387a19671a37143717031a6217621)) = box27686_29_gram936_run0 := by decide +kernel

private theorem box27686_29_gram936_run : box27686_29_gram934_right.bind (run row27686Orientation.signs 30 0x81628132826186b996b861a5987382738173217396719741a621862176213270974086b961a587a381732173914387a19671a37143717031a6217621) = box27686_29_gram936_run0 :=
  box27686_29_gram936_run0_eq

def box27686_29_gram936 : Tree 12 := .close 30 0x81628132826186b996b861a5987382738173217396719741a621862176213270974086b961a587a381732173914387a19671a37143717031a6217621
private theorem box27686_29_gram936_checked : box27686_29_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram934_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram936_run (by decide +kernel)

def box27686_29_gram934 : Tree 12 := .split 44 0x61a576a2a62161a5a62161a5a62161a5a621a9409740914061a590a3a9839873a621a9409840974061a590a38493a983a273827321738073a65363528471a05140313270a940984087a3a073807350739143a37143717031 1 7 (-79952770717216) box27686_29_gram935 box27686_29_gram936
private theorem box27686_29_gram934_checked : box27686_29_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram930_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram934_run box27686_29_gram934_left_eq box27686_29_gram934_right_eq box27686_29_gram935_checked box27686_29_gram936_checked

def box27686_29_gram930 : Tree 12 := .split 13 0x632060528471503152735371a34184a787a387a175a1a471a341 3 7 (15508197612838) box27686_29_gram931 box27686_29_gram934
private theorem box27686_29_gram930_checked : box27686_29_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram926_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram930_run box27686_29_gram930_left_eq box27686_29_gram930_right_eq box27686_29_gram931_checked box27686_29_gram934_checked

def box27686_29_gram926 : Tree 12 := .split 6 0x973132709143637143717031 1 10 (130234901195555) box27686_29_gram927 box27686_29_gram930
theorem box27686_29_gram926_checked : box27686_29_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram916_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram926_run box27686_29_gram926_left_eq box27686_29_gram926_right_eq box27686_29_gram927_checked box27686_29_gram930_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
