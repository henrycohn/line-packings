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
private theorem box27686_31_gram2845_run : box27686_31_gram2831_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2831_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2831_right

private def box27686_31_gram2845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2831_right 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram2845_left : Option (Grid 12) := box27686_31_gram2845_leftRows.map Grid.ofRows
private theorem box27686_31_gram2845_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2831_right 0 0 1 7 (-63048999460579) false = box27686_31_gram2845_left := by decide +kernel

private def box27686_31_gram2845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2831_right 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram2845_right : Option (Grid 12) := box27686_31_gram2845_rightRows.map Grid.ofRows
private theorem box27686_31_gram2845_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2831_right 0 0 1 7 (-63048999460579) true = box27686_31_gram2845_right := by decide +kernel

private def box27686_31_gram2846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2845_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_31_gram2846_run0 : Option (Grid 12) := box27686_31_gram2846_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2846_run0_eq : (box27686_31_gram2845_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_31_gram2846_run0 := by decide +kernel

private theorem box27686_31_gram2846_run : box27686_31_gram2845_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_31_gram2846_run0 :=
  box27686_31_gram2846_run0_eq

private def box27686_31_gram2846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2846_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2846_left : Option (Grid 12) := box27686_31_gram2846_leftRows.map Grid.ofRows
private theorem box27686_31_gram2846_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2846_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2846_left := by decide +kernel

private def box27686_31_gram2846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2846_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2846_right : Option (Grid 12) := box27686_31_gram2846_rightRows.map Grid.ofRows
private theorem box27686_31_gram2846_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2846_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2846_right := by decide +kernel

private def box27686_31_gram2847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2846_left.bind (run row27686Orientation.signs 10 0x9740217363724031327043a7a371537197317031))).map Grid.toRows)
private def box27686_31_gram2847_run0 : Option (Grid 12) := box27686_31_gram2847_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2847_run0_eq : (box27686_31_gram2846_left.bind (run row27686Orientation.signs 10 0x9740217363724031327043a7a371537197317031)) = box27686_31_gram2847_run0 := by decide +kernel

private theorem box27686_31_gram2847_run : box27686_31_gram2846_left.bind (run row27686Orientation.signs 10 0x9740217363724031327043a7a371537197317031) = box27686_31_gram2847_run0 :=
  box27686_31_gram2847_run0_eq

private def box27686_31_gram2847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2847_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2847_left : Option (Grid 12) := box27686_31_gram2847_leftRows.map Grid.ofRows
private theorem box27686_31_gram2847_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2847_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2847_left := by decide +kernel

private def box27686_31_gram2847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2847_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2847_right : Option (Grid 12) := box27686_31_gram2847_rightRows.map Grid.ofRows
private theorem box27686_31_gram2847_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2847_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2847_right := by decide +kernel

private def box27686_31_gram2848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2847_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a59671a62186217621984086b996b86175819396718471862176219840974061a5849381939873a27382738073a653765391439043635287a1847153714031984084a743a787a380a35273a07375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2848_run0 : Option (Grid 12) := box27686_31_gram2848_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2848_run0_eq : (box27686_31_gram2847_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a59671a62186217621984086b996b86175819396718471862176219840974061a5849381939873a27382738073a653765391439043635287a1847153714031984084a743a787a380a35273a07375a182a1a471a371)) = box27686_31_gram2848_run0 := by decide +kernel

private def box27686_31_gram2848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2848_run0.bind (run row27686Orientation.signs 16 0x8162826186b996b898b661a59671a62186217621984086b996b8617581939671))).map Grid.toRows)
private def box27686_31_gram2848_run32 : Option (Grid 12) := box27686_31_gram2848_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2848_run32_eq : (box27686_31_gram2848_run0.bind (run row27686Orientation.signs 16 0x8162826186b996b898b661a59671a62186217621984086b996b8617581939671)) = box27686_31_gram2848_run32 := by decide +kernel

private theorem box27686_31_gram2848_run : box27686_31_gram2847_left.bind (run row27686Orientation.signs 48 0x8162826186b996b898b661a59671a62186217621984086b996b86175819396718471862176219840974061a5849381939873a27382738073a653765391439043635287a1847153714031984084a743a787a380a35273a07375a182a1a471a371) = box27686_31_gram2848_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x8162826186b996b898b661a59671a62186217621984086b996b86175819396718471862176219840974061a5849381939873a27382738073a653765391439043635287a1847153714031984084a743a787a380a35273a07375a182a1a471a371 box27686_31_gram2848_run0_eq (box27686_31_gram2848_run32_eq)

def box27686_31_gram2848 : Tree 12 := .close 48 0x8162826186b996b898b661a59671a62186217621984086b996b86175819396718471862176219840974061a5849381939873a27382738073a653765391439043635287a1847153714031984084a743a787a380a35273a07375a182a1a471a371
private theorem box27686_31_gram2848_checked : box27686_31_gram2848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2847_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2848_run (by decide +kernel)

private def box27686_31_gram2849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2847_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596718261a62186217621984086b961a596718471a621762161a581939873a6219840974061a5849382738073a653765391439043635253714031984084a743a787a3a2735273807375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2849_run0 : Option (Grid 12) := box27686_31_gram2849_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2849_run0_eq : (box27686_31_gram2847_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596718261a62186217621984086b961a596718471a621762161a581939873a6219840974061a5849382738073a653765391439043635253714031984084a743a787a3a2735273807375a182a1a471a371)) = box27686_31_gram2849_run0 := by decide +kernel

private def box27686_31_gram2849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2849_run0.bind (run row27686Orientation.signs 13 0x862186b996b898b661a596718261a62186217621984086b961a5))).map Grid.toRows)
private def box27686_31_gram2849_run32 : Option (Grid 12) := box27686_31_gram2849_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2849_run32_eq : (box27686_31_gram2849_run0.bind (run row27686Orientation.signs 13 0x862186b996b898b661a596718261a62186217621984086b961a5)) = box27686_31_gram2849_run32 := by decide +kernel

private theorem box27686_31_gram2849_run : box27686_31_gram2847_right.bind (run row27686Orientation.signs 45 0x862186b996b898b661a596718261a62186217621984086b961a596718471a621762161a581939873a6219840974061a5849382738073a653765391439043635253714031984084a743a787a3a2735273807375a182a1a471a371) = box27686_31_gram2849_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862186b996b898b661a596718261a62186217621984086b961a596718471a621762161a581939873a6219840974061a5849382738073a653765391439043635253714031984084a743a787a3a2735273807375a182a1a471a371 box27686_31_gram2849_run0_eq (box27686_31_gram2849_run32_eq)

def box27686_31_gram2849 : Tree 12 := .close 45 0x862186b996b898b661a596718261a62186217621984086b961a596718471a621762161a581939873a6219840974061a5849382738073a653765391439043635253714031984084a743a787a3a2735273807375a182a1a471a371
private theorem box27686_31_gram2849_checked : box27686_31_gram2849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2847_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2849_run (by decide +kernel)

def box27686_31_gram2847 : Tree 12 := .split 10 0x9740217363724031327043a7a371537197317031 1 10 (136869301531349) box27686_31_gram2848 box27686_31_gram2849
private theorem box27686_31_gram2847_checked : box27686_31_gram2847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2846_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2847_run box27686_31_gram2847_left_eq box27686_31_gram2847_right_eq box27686_31_gram2848_checked box27686_31_gram2849_checked

private def box27686_31_gram2850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2846_right.bind (run row27686Orientation.signs 14 0x84a7217380739143904363724031327043a787a3a371537197317031))).map Grid.toRows)
private def box27686_31_gram2850_run0 : Option (Grid 12) := box27686_31_gram2850_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2850_run0_eq : (box27686_31_gram2846_right.bind (run row27686Orientation.signs 14 0x84a7217380739143904363724031327043a787a3a371537197317031)) = box27686_31_gram2850_run0 := by decide +kernel

private theorem box27686_31_gram2850_run : box27686_31_gram2846_right.bind (run row27686Orientation.signs 14 0x84a7217380739143904363724031327043a787a3a371537197317031) = box27686_31_gram2850_run0 :=
  box27686_31_gram2850_run0_eq

private def box27686_31_gram2850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2850_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2850_left : Option (Grid 12) := box27686_31_gram2850_leftRows.map Grid.ofRows
private theorem box27686_31_gram2850_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2850_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2850_left := by decide +kernel

private def box27686_31_gram2850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2850_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2850_right : Option (Grid 12) := box27686_31_gram2850_rightRows.map Grid.ofRows
private theorem box27686_31_gram2850_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2850_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2850_right := by decide +kernel

private def box27686_31_gram2851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2850_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b896756175978382738073984387a184a196718621762161a581938273984387a184a19571a621974061a58193a273a653765398439143635284715371984084a743a787a38193527375a182a1a471a3719840))).map Grid.toRows)
private def box27686_31_gram2851_run0 : Option (Grid 12) := box27686_31_gram2851_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2851_run0_eq : (box27686_31_gram2850_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b896756175978382738073984387a184a196718621762161a581938273984387a184a19571a621974061a58193a273a653765398439143635284715371984084a743a787a38193527375a182a1a471a3719840)) = box27686_31_gram2851_run0 := by decide +kernel

private def box27686_31_gram2851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2851_run0.bind (run row27686Orientation.signs 17 0x60828072607276816081826186b996b896756175978382738073984387a184a19671))).map Grid.toRows)
private def box27686_31_gram2851_run32 : Option (Grid 12) := box27686_31_gram2851_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2851_run32_eq : (box27686_31_gram2851_run0.bind (run row27686Orientation.signs 17 0x60828072607276816081826186b996b896756175978382738073984387a184a19671)) = box27686_31_gram2851_run32 := by decide +kernel

private theorem box27686_31_gram2851_run : box27686_31_gram2850_left.bind (run row27686Orientation.signs 49 0x60828072607276816081826186b996b896756175978382738073984387a184a196718621762161a581938273984387a184a19571a621974061a58193a273a653765398439143635284715371984084a743a787a38193527375a182a1a471a3719840) = box27686_31_gram2851_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x60828072607276816081826186b996b896756175978382738073984387a184a196718621762161a581938273984387a184a19571a621974061a58193a273a653765398439143635284715371984084a743a787a38193527375a182a1a471a3719840 box27686_31_gram2851_run0_eq (box27686_31_gram2851_run32_eq)

def box27686_31_gram2851 : Tree 12 := .close 49 0x60828072607276816081826186b996b896756175978382738073984387a184a196718621762161a581938273984387a184a19571a621974061a58193a273a653765398439143635284715371984084a743a787a38193527375a182a1a471a3719840
private theorem box27686_31_gram2851_checked : box27686_31_gram2851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2850_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2851_run (by decide +kernel)

private def box27686_31_gram2852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2850_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b9967561758193827396717621984061a5957184719741a62161a584938193a2738073a6537653914390436352984084a743a787a3527375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2852_run0 : Option (Grid 12) := box27686_31_gram2852_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2852_run0_eq : (box27686_31_gram2850_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b9967561758193827396717621984061a5957184719741a62161a584938193a2738073a6537653914390436352984084a743a787a3527375a182a1a471a371)) = box27686_31_gram2852_run0 := by decide +kernel

private def box27686_31_gram2852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2852_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967186217621))).map Grid.toRows)
private def box27686_31_gram2852_run32 : Option (Grid 12) := box27686_31_gram2852_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2852_run32_eq : (box27686_31_gram2852_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967186217621)) = box27686_31_gram2852_run32 := by decide +kernel

private theorem box27686_31_gram2852_run : box27686_31_gram2850_right.bind (run row27686Orientation.signs 38 0x86b996b898b696718621762186b9967561758193827396717621984061a5957184719741a62161a584938193a2738073a6537653914390436352984084a743a787a3527375a182a1a471a371) = box27686_31_gram2852_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b696718621762186b9967561758193827396717621984061a5957184719741a62161a584938193a2738073a6537653914390436352984084a743a787a3527375a182a1a471a371 box27686_31_gram2852_run0_eq (box27686_31_gram2852_run32_eq)

def box27686_31_gram2852 : Tree 12 := .close 38 0x86b996b898b696718621762186b9967561758193827396717621984061a5957184719741a62161a584938193a2738073a6537653914390436352984084a743a787a3527375a182a1a471a371
private theorem box27686_31_gram2852_checked : box27686_31_gram2852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2850_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2852_run (by decide +kernel)

def box27686_31_gram2850 : Tree 12 := .split 14 0x84a7217380739143904363724031327043a787a3a371537197317031 1 10 (136869301531349) box27686_31_gram2851 box27686_31_gram2852
private theorem box27686_31_gram2850_checked : box27686_31_gram2850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2846_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2850_run box27686_31_gram2850_left_eq box27686_31_gram2850_right_eq box27686_31_gram2851_checked box27686_31_gram2852_checked

def box27686_31_gram2846 : Tree 12 := .split 2 0x75a1a471 3 7 (63243988010995) box27686_31_gram2847 box27686_31_gram2850
private theorem box27686_31_gram2846_checked : box27686_31_gram2846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2845_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2846_run box27686_31_gram2846_left_eq box27686_31_gram2846_right_eq box27686_31_gram2847_checked box27686_31_gram2850_checked

private def box27686_31_gram2853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2845_right.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram2853_run0 : Option (Grid 12) := box27686_31_gram2853_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2853_run0_eq : (box27686_31_gram2845_right.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031)) = box27686_31_gram2853_run0 := by decide +kernel

private theorem box27686_31_gram2853_run : box27686_31_gram2845_right.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031) = box27686_31_gram2853_run0 :=
  box27686_31_gram2853_run0_eq

private def box27686_31_gram2853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2853_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2853_left : Option (Grid 12) := box27686_31_gram2853_leftRows.map Grid.ofRows
private theorem box27686_31_gram2853_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2853_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2853_left := by decide +kernel

private def box27686_31_gram2853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2853_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2853_right : Option (Grid 12) := box27686_31_gram2853_rightRows.map Grid.ofRows
private theorem box27686_31_gram2853_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2853_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2853_right := by decide +kernel

private def box27686_31_gram2854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2853_left.bind (run row27686Orientation.signs 23 0x617576216175762161a59731a62161a5a2732173a6537653914390436352403132705273a073a371537143717031))).map Grid.toRows)
private def box27686_31_gram2854_run0 : Option (Grid 12) := box27686_31_gram2854_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2854_run0_eq : (box27686_31_gram2853_left.bind (run row27686Orientation.signs 23 0x617576216175762161a59731a62161a5a2732173a6537653914390436352403132705273a073a371537143717031)) = box27686_31_gram2854_run0 := by decide +kernel

private theorem box27686_31_gram2854_run : box27686_31_gram2853_left.bind (run row27686Orientation.signs 23 0x617576216175762161a59731a62161a5a2732173a6537653914390436352403132705273a073a371537143717031) = box27686_31_gram2854_run0 :=
  box27686_31_gram2854_run0_eq

private def box27686_31_gram2854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2854_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2854_left : Option (Grid 12) := box27686_31_gram2854_leftRows.map Grid.ofRows
private theorem box27686_31_gram2854_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2854_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2854_left := by decide +kernel

private def box27686_31_gram2854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2854_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2854_right : Option (Grid 12) := box27686_31_gram2854_rightRows.map Grid.ofRows
private theorem box27686_31_gram2854_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2854_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2854_right := by decide +kernel

private def box27686_31_gram2855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2854_left.bind (run row27686Orientation.signs 29 0x86b996b898b69843967184719731862186b96175849381938273914396717621984084a743a7617587a380a3807387a175a182a1a471a3717621))).map Grid.toRows)
private def box27686_31_gram2855_run0 : Option (Grid 12) := box27686_31_gram2855_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2855_run0_eq : (box27686_31_gram2854_left.bind (run row27686Orientation.signs 29 0x86b996b898b69843967184719731862186b96175849381938273914396717621984084a743a7617587a380a3807387a175a182a1a471a3717621)) = box27686_31_gram2855_run0 := by decide +kernel

private theorem box27686_31_gram2855_run : box27686_31_gram2854_left.bind (run row27686Orientation.signs 29 0x86b996b898b69843967184719731862186b96175849381938273914396717621984084a743a7617587a380a3807387a175a182a1a471a3717621) = box27686_31_gram2855_run0 :=
  box27686_31_gram2855_run0_eq

def box27686_31_gram2855 : Tree 12 := .close 29 0x86b996b898b69843967184719731862186b96175849381938273914396717621984084a743a7617587a380a3807387a175a182a1a471a3717621
private theorem box27686_31_gram2855_checked : box27686_31_gram2855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2854_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2855_run (by decide +kernel)

private def box27686_31_gram2856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2854_right.bind (run row27686Orientation.signs 24 0x8621984086b984a7617587a196717621984061758273817380739143762184a743a7617587a387a175a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2856_run0 : Option (Grid 12) := box27686_31_gram2856_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2856_run0_eq : (box27686_31_gram2854_right.bind (run row27686Orientation.signs 24 0x8621984086b984a7617587a196717621984061758273817380739143762184a743a7617587a387a175a182a1a471a371)) = box27686_31_gram2856_run0 := by decide +kernel

private theorem box27686_31_gram2856_run : box27686_31_gram2854_right.bind (run row27686Orientation.signs 24 0x8621984086b984a7617587a196717621984061758273817380739143762184a743a7617587a387a175a182a1a471a371) = box27686_31_gram2856_run0 :=
  box27686_31_gram2856_run0_eq

private def box27686_31_gram2856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2856_run0 0 0 1 7 (-57611850238481) false).map Grid.toRows)
private def box27686_31_gram2856_left : Option (Grid 12) := box27686_31_gram2856_leftRows.map Grid.ofRows
private theorem box27686_31_gram2856_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2856_run0 0 0 1 7 (-57611850238481) false = box27686_31_gram2856_left := by decide +kernel

private def box27686_31_gram2856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2856_run0 0 0 1 7 (-57611850238481) true).map Grid.toRows)
private def box27686_31_gram2856_right : Option (Grid 12) := box27686_31_gram2856_rightRows.map Grid.ofRows
private theorem box27686_31_gram2856_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2856_run0 0 0 1 7 (-57611850238481) true = box27686_31_gram2856_right := by decide +kernel

private def box27686_31_gram2857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2856_left.bind (run row27686Orientation.signs 27 0x61b8b19898b6b1938193984391439671867184719731762186b943a798b6617587a381732173914375a19671a471a371437197317621))).map Grid.toRows)
private def box27686_31_gram2857_run0 : Option (Grid 12) := box27686_31_gram2857_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2857_run0_eq : (box27686_31_gram2856_left.bind (run row27686Orientation.signs 27 0x61b8b19898b6b1938193984391439671867184719731762186b943a798b6617587a381732173914375a19671a471a371437197317621)) = box27686_31_gram2857_run0 := by decide +kernel

private theorem box27686_31_gram2857_run : box27686_31_gram2856_left.bind (run row27686Orientation.signs 27 0x61b8b19898b6b1938193984391439671867184719731762186b943a798b6617587a381732173914375a19671a471a371437197317621) = box27686_31_gram2857_run0 :=
  box27686_31_gram2857_run0_eq

def box27686_31_gram2857 : Tree 12 := .close 27 0x61b8b19898b6b1938193984391439671867184719731762186b943a798b6617587a381732173914375a19671a471a371437197317621
private theorem box27686_31_gram2857_checked : box27686_31_gram2857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2856_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2857_run (by decide +kernel)

private def box27686_31_gram2858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2856_right.bind (run row27686Orientation.signs 19 0x96b898b69873967186719731984086b984a798b6617587a3914375a19671a371437197317621))).map Grid.toRows)
private def box27686_31_gram2858_run0 : Option (Grid 12) := box27686_31_gram2858_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2858_run0_eq : (box27686_31_gram2856_right.bind (run row27686Orientation.signs 19 0x96b898b69873967186719731984086b984a798b6617587a3914375a19671a371437197317621)) = box27686_31_gram2858_run0 := by decide +kernel

private theorem box27686_31_gram2858_run : box27686_31_gram2856_right.bind (run row27686Orientation.signs 19 0x96b898b69873967186719731984086b984a798b6617587a3914375a19671a371437197317621) = box27686_31_gram2858_run0 :=
  box27686_31_gram2858_run0_eq

def box27686_31_gram2858 : Tree 12 := .close 19 0x96b898b69873967186719731984086b984a798b6617587a3914375a19671a371437197317621
private theorem box27686_31_gram2858_checked : box27686_31_gram2858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2856_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2858_run (by decide +kernel)

def box27686_31_gram2856 : Tree 12 := .split 24 0x8621984086b984a7617587a196717621984061758273817380739143762184a743a7617587a387a175a182a1a471a371 1 7 (-57611850238481) box27686_31_gram2857 box27686_31_gram2858
private theorem box27686_31_gram2856_checked : box27686_31_gram2856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2854_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2856_run box27686_31_gram2856_left_eq box27686_31_gram2856_right_eq box27686_31_gram2857_checked box27686_31_gram2858_checked

def box27686_31_gram2854 : Tree 12 := .split 23 0x617576216175762161a59731a62161a5a2732173a6537653914390436352403132705273a073a371537143717031 1 10 (136869301531349) box27686_31_gram2855 box27686_31_gram2856
private theorem box27686_31_gram2854_checked : box27686_31_gram2854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2853_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2854_run box27686_31_gram2854_left_eq box27686_31_gram2854_right_eq box27686_31_gram2855_checked box27686_31_gram2856_checked

private def box27686_31_gram2859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2853_right.bind (run row27686Orientation.signs 26 0x6175762161a5a62161a59731a62161a5a2732173a65376539143904363524031327043a787a35273a072a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram2859_run0 : Option (Grid 12) := box27686_31_gram2859_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2859_run0_eq : (box27686_31_gram2853_right.bind (run row27686Orientation.signs 26 0x6175762161a5a62161a59731a62161a5a2732173a65376539143904363524031327043a787a35273a072a3715371437170313270)) = box27686_31_gram2859_run0 := by decide +kernel

private theorem box27686_31_gram2859_run : box27686_31_gram2853_right.bind (run row27686Orientation.signs 26 0x6175762161a5a62161a59731a62161a5a2732173a65376539143904363524031327043a787a35273a072a3715371437170313270) = box27686_31_gram2859_run0 :=
  box27686_31_gram2859_run0_eq

private def box27686_31_gram2859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2859_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2859_left : Option (Grid 12) := box27686_31_gram2859_leftRows.map Grid.ofRows
private theorem box27686_31_gram2859_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2859_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2859_left := by decide +kernel

private def box27686_31_gram2859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2859_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2859_right : Option (Grid 12) := box27686_31_gram2859_rightRows.map Grid.ofRows
private theorem box27686_31_gram2859_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2859_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2859_right := by decide +kernel

private def box27686_31_gram2860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2859_left.bind (run row27686Orientation.signs 27 0x86b996b898b6984396718471862186b96175849381938273914396717621984084a743a7617587a3807387a175a182a1a471a3717621))).map Grid.toRows)
private def box27686_31_gram2860_run0 : Option (Grid 12) := box27686_31_gram2860_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2860_run0_eq : (box27686_31_gram2859_left.bind (run row27686Orientation.signs 27 0x86b996b898b6984396718471862186b96175849381938273914396717621984084a743a7617587a3807387a175a182a1a471a3717621)) = box27686_31_gram2860_run0 := by decide +kernel

private theorem box27686_31_gram2860_run : box27686_31_gram2859_left.bind (run row27686Orientation.signs 27 0x86b996b898b6984396718471862186b96175849381938273914396717621984084a743a7617587a3807387a175a182a1a471a3717621) = box27686_31_gram2860_run0 :=
  box27686_31_gram2860_run0_eq

def box27686_31_gram2860 : Tree 12 := .close 27 0x86b996b898b6984396718471862186b96175849381938273914396717621984084a743a7617587a3807387a175a182a1a471a3717621
private theorem box27686_31_gram2860_checked : box27686_31_gram2860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2859_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2860_run (by decide +kernel)

private def box27686_31_gram2861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2859_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b996b898b6617581938073826186217621984086b996b884a798b6819387a1967182618621984086b984a798b661758193807387a19671973186217621984086b9617581938273807391439043967140317621984084a743a7617587a380a3a273a073807387a175a182a1a471a3717621))).map Grid.toRows)
private def box27686_31_gram2861_run0 : Option (Grid 12) := box27686_31_gram2861_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2861_run0_eq : (box27686_31_gram2859_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b996b898b6617581938073826186217621984086b996b884a798b6819387a1967182618621984086b984a798b661758193807387a19671973186217621984086b9617581938273807391439043967140317621984084a743a7617587a380a3a273a073807387a175a182a1a471a3717621)) = box27686_31_gram2861_run0 := by decide +kernel

private def box27686_31_gram2861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2861_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b996b898b6617581938073826186217621984086b996b884a798b6819387a1967182618621984086b984a798b661758193))).map Grid.toRows)
private def box27686_31_gram2861_run32 : Option (Grid 12) := box27686_31_gram2861_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2861_run32_eq : (box27686_31_gram2861_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b996b898b6617581938073826186217621984086b996b884a798b6819387a1967182618621984086b984a798b661758193)) = box27686_31_gram2861_run32 := by decide +kernel

private def box27686_31_gram2861_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2861_run32.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_31_gram2861_run64 : Option (Grid 12) := box27686_31_gram2861_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2861_run64_eq : (box27686_31_gram2861_run32.bind (run row27686Orientation.signs 1 0x4098)) = box27686_31_gram2861_run64 := by decide +kernel

private theorem box27686_31_gram2861_run : box27686_31_gram2859_right.bind (run row27686Orientation.signs 65 0x409884a798b687a3a38287328261862186b996b898b6617581938073826186217621984086b996b884a798b6819387a1967182618621984086b984a798b661758193807387a19671973186217621984086b9617581938273807391439043967140317621984084a743a7617587a380a3a273a073807387a175a182a1a471a3717621) = box27686_31_gram2861_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x409884a798b687a3a38287328261862186b996b898b6617581938073826186217621984086b996b884a798b6819387a1967182618621984086b984a798b661758193807387a19671973186217621984086b9617581938273807391439043967140317621984084a743a7617587a380a3a273a073807387a175a182a1a471a3717621 box27686_31_gram2861_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x409884a798b687a3a38287328261862186b996b898b6617581938073826186217621984086b996b884a798b6819387a1967182618621984086b984a798b661758193 box27686_31_gram2861_run32_eq (box27686_31_gram2861_run64_eq))

def box27686_31_gram2861 : Tree 12 := .close 65 0x409884a798b687a3a38287328261862186b996b898b6617581938073826186217621984086b996b884a798b6819387a1967182618621984086b984a798b661758193807387a19671973186217621984086b9617581938273807391439043967140317621984084a743a7617587a380a3a273a073807387a175a182a1a471a3717621
private theorem box27686_31_gram2861_checked : box27686_31_gram2861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2859_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2861_run (by decide +kernel)

def box27686_31_gram2859 : Tree 12 := .split 26 0x6175762161a5a62161a59731a62161a5a2732173a65376539143904363524031327043a787a35273a072a3715371437170313270 1 10 (136869301531349) box27686_31_gram2860 box27686_31_gram2861
private theorem box27686_31_gram2859_checked : box27686_31_gram2859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2853_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2859_run box27686_31_gram2859_left_eq box27686_31_gram2859_right_eq box27686_31_gram2860_checked box27686_31_gram2861_checked

def box27686_31_gram2853 : Tree 12 := .split 7 0x6372327043a775a1a471a3717031 3 7 (63243988010995) box27686_31_gram2854 box27686_31_gram2859
private theorem box27686_31_gram2853_checked : box27686_31_gram2853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2845_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2853_run box27686_31_gram2853_left_eq box27686_31_gram2853_right_eq box27686_31_gram2854_checked box27686_31_gram2859_checked

def box27686_31_gram2845 : Tree 12 := .split 0 0x0 1 7 (-63048999460579) box27686_31_gram2846 box27686_31_gram2853
theorem box27686_31_gram2845_checked : box27686_31_gram2845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2831_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2845_run box27686_31_gram2845_left_eq box27686_31_gram2845_right_eq box27686_31_gram2846_checked box27686_31_gram2853_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
