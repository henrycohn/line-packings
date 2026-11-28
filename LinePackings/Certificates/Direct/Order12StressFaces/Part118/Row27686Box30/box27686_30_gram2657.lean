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
private theorem box27686_30_gram2657_run : box27686_30_gram2645_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2645_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2645_right

private def box27686_30_gram2657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2645_right 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2657_left : Option (Grid 12) := box27686_30_gram2657_leftRows.map Grid.ofRows
private theorem box27686_30_gram2657_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2645_right 0 0 1 7 (-62734214503372) false = box27686_30_gram2657_left := by decide +kernel

private def box27686_30_gram2657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2645_right 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2657_right : Option (Grid 12) := box27686_30_gram2657_rightRows.map Grid.ofRows
private theorem box27686_30_gram2657_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2645_right 0 0 1 7 (-62734214503372) true = box27686_30_gram2657_right := by decide +kernel

private def box27686_30_gram2658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2657_left.bind (run row27686Orientation.signs 8 0x76536372a675507375a1a47163717031))).map Grid.toRows)
private def box27686_30_gram2658_run0 : Option (Grid 12) := box27686_30_gram2658_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2658_run0_eq : (box27686_30_gram2657_left.bind (run row27686Orientation.signs 8 0x76536372a675507375a1a47163717031)) = box27686_30_gram2658_run0 := by decide +kernel

private theorem box27686_30_gram2658_run : box27686_30_gram2657_left.bind (run row27686Orientation.signs 8 0x76536372a675507375a1a47163717031) = box27686_30_gram2658_run0 :=
  box27686_30_gram2658_run0_eq

private def box27686_30_gram2658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2658_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2658_left : Option (Grid 12) := box27686_30_gram2658_leftRows.map Grid.ofRows
private theorem box27686_30_gram2658_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2658_run0 0 0 3 7 (62869152204140) false = box27686_30_gram2658_left := by decide +kernel

private def box27686_30_gram2658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2658_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2658_right : Option (Grid 12) := box27686_30_gram2658_rightRows.map Grid.ofRows
private theorem box27686_30_gram2658_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2658_run0 0 0 3 7 (62869152204140) true = box27686_30_gram2658_right := by decide +kernel

private def box27686_30_gram2659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2658_left.bind (run row27686Orientation.signs 24 0x6352a9409740849352732173807391439043503140313270984084a743a787a380a3a0736372a3715371973170313270))).map Grid.toRows)
private def box27686_30_gram2659_run0 : Option (Grid 12) := box27686_30_gram2659_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2659_run0_eq : (box27686_30_gram2658_left.bind (run row27686Orientation.signs 24 0x6352a9409740849352732173807391439043503140313270984084a743a787a380a3a0736372a3715371973170313270)) = box27686_30_gram2659_run0 := by decide +kernel

private theorem box27686_30_gram2659_run : box27686_30_gram2658_left.bind (run row27686Orientation.signs 24 0x6352a9409740849352732173807391439043503140313270984084a743a787a380a3a0736372a3715371973170313270) = box27686_30_gram2659_run0 :=
  box27686_30_gram2659_run0_eq

private def box27686_30_gram2659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2659_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2659_left : Option (Grid 12) := box27686_30_gram2659_leftRows.map Grid.ofRows
private theorem box27686_30_gram2659_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2659_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2659_left := by decide +kernel

private def box27686_30_gram2659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2659_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2659_right : Option (Grid 12) := box27686_30_gram2659_rightRows.map Grid.ofRows
private theorem box27686_30_gram2659_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2659_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2659_right := by decide +kernel

private def box27686_30_gram2660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2659_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984086b996b861759671847186217621984061a5849381939783987382738073a65376539143635284715371984084a743a787a3527375a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2660_run0 : Option (Grid 12) := box27686_30_gram2660_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2660_run0_eq : (box27686_30_gram2659_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984086b996b861759671847186217621984061a5849381939783987382738073a65376539143635284715371984084a743a787a3527375a182a1a471a371)) = box27686_30_gram2660_run0 := by decide +kernel

private def box27686_30_gram2660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2660_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6637596718621))).map Grid.toRows)
private def box27686_30_gram2660_run32 : Option (Grid 12) := box27686_30_gram2660_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2660_run32_eq : (box27686_30_gram2660_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6637596718621)) = box27686_30_gram2660_run32 := by decide +kernel

private theorem box27686_30_gram2660_run : box27686_30_gram2659_left.bind (run row27686Orientation.signs 39 0x63b996b8b39898b66375967186217621984086b996b861759671847186217621984061a5849381939783987382738073a65376539143635284715371984084a743a787a3527375a182a1a471a371) = box27686_30_gram2660_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b66375967186217621984086b996b861759671847186217621984061a5849381939783987382738073a65376539143635284715371984084a743a787a3527375a182a1a471a371 box27686_30_gram2660_run0_eq (box27686_30_gram2660_run32_eq)

def box27686_30_gram2660 : Tree 12 := .close 39 0x63b996b8b39898b66375967186217621984086b996b861759671847186217621984061a5849381939783987382738073a65376539143635284715371984084a743a787a3527375a182a1a471a371
private theorem box27686_30_gram2660_checked : box27686_30_gram2660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2659_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2660_run (by decide +kernel)

private def box27686_30_gram2661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2659_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b9967561758193807387a1967195718471974176219840974061a584938193987382738073a653914390437692635284715371403192a0a940984084a743a787a396a392a38193a273527375a182a1a471a371a0519840))).map Grid.toRows)
private def box27686_30_gram2661_run0 : Option (Grid 12) := box27686_30_gram2661_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2661_run0_eq : (box27686_30_gram2659_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b9967561758193807387a1967195718471974176219840974061a584938193987382738073a653914390437692635284715371403192a0a940984084a743a787a396a392a38193a273527375a182a1a471a371a0519840)) = box27686_30_gram2661_run0 := by decide +kernel

private def box27686_30_gram2661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2661_run0.bind (run row27686Orientation.signs 19 0x86b996b898b6967186217621984086b9967561758193807387a1967195718471974176219840))).map Grid.toRows)
private def box27686_30_gram2661_run32 : Option (Grid 12) := box27686_30_gram2661_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2661_run32_eq : (box27686_30_gram2661_run0.bind (run row27686Orientation.signs 19 0x86b996b898b6967186217621984086b9967561758193807387a1967195718471974176219840)) = box27686_30_gram2661_run32 := by decide +kernel

private theorem box27686_30_gram2661_run : box27686_30_gram2659_right.bind (run row27686Orientation.signs 51 0x86b996b898b6967186217621984086b9967561758193807387a1967195718471974176219840974061a584938193987382738073a653914390437692635284715371403192a0a940984084a743a787a396a392a38193a273527375a182a1a471a371a0519840) = box27686_30_gram2661_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86b996b898b6967186217621984086b9967561758193807387a1967195718471974176219840974061a584938193987382738073a653914390437692635284715371403192a0a940984084a743a787a396a392a38193a273527375a182a1a471a371a0519840 box27686_30_gram2661_run0_eq (box27686_30_gram2661_run32_eq)

def box27686_30_gram2661 : Tree 12 := .close 51 0x86b996b898b6967186217621984086b9967561758193807387a1967195718471974176219840974061a584938193987382738073a653914390437692635284715371403192a0a940984084a743a787a396a392a38193a273527375a182a1a471a371a0519840
private theorem box27686_30_gram2661_checked : box27686_30_gram2661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2659_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2661_run (by decide +kernel)

def box27686_30_gram2659 : Tree 12 := .split 24 0x6352a9409740849352732173807391439043503140313270984084a743a787a380a3a0736372a3715371973170313270 1 10 (136536296550634) box27686_30_gram2660 box27686_30_gram2661
private theorem box27686_30_gram2659_checked : box27686_30_gram2659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2658_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2659_run box27686_30_gram2659_left_eq box27686_30_gram2659_right_eq box27686_30_gram2660_checked box27686_30_gram2661_checked

private def box27686_30_gram2662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2658_right.bind (run row27686Orientation.signs 23 0x847184a7819387a198408493819398402173807391439043637250314031327084a743a787a3a371537197317031))).map Grid.toRows)
private def box27686_30_gram2662_run0 : Option (Grid 12) := box27686_30_gram2662_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2662_run0_eq : (box27686_30_gram2658_right.bind (run row27686Orientation.signs 23 0x847184a7819387a198408493819398402173807391439043637250314031327084a743a787a3a371537197317031)) = box27686_30_gram2662_run0 := by decide +kernel

private theorem box27686_30_gram2662_run : box27686_30_gram2658_right.bind (run row27686Orientation.signs 23 0x847184a7819387a198408493819398402173807391439043637250314031327084a743a787a3a371537197317031) = box27686_30_gram2662_run0 :=
  box27686_30_gram2662_run0_eq

private def box27686_30_gram2662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2662_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2662_left : Option (Grid 12) := box27686_30_gram2662_leftRows.map Grid.ofRows
private theorem box27686_30_gram2662_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2662_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2662_left := by decide +kernel

private def box27686_30_gram2662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2662_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2662_right : Option (Grid 12) := box27686_30_gram2662_rightRows.map Grid.ofRows
private theorem box27686_30_gram2662_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2662_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2662_right := by decide +kernel

private def box27686_30_gram2663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2662_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a186217621984086b996b861a596a38193827380739843635287a184a19571a6218621a940974061a58193a27382735273a6537653984391439043635284715371403132a043a7a67587a38193527375a182a1a471a371a0519840))).map Grid.toRows)
private def box27686_30_gram2663_run0 : Option (Grid 12) := box27686_30_gram2663_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2663_run0_eq : (box27686_30_gram2662_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a186217621984086b996b861a596a38193827380739843635287a184a19571a6218621a940974061a58193a27382735273a6537653984391439043635284715371403132a043a7a67587a38193527375a182a1a471a371a0519840)) = box27686_30_gram2663_run0 := by decide +kernel

private def box27686_30_gram2663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2663_run0.bind (run row27686Orientation.signs 19 0x86b996b898b69675978387a186217621984086b996b861a596a38193827380739843635287a1))).map Grid.toRows)
private def box27686_30_gram2663_run32 : Option (Grid 12) := box27686_30_gram2663_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2663_run32_eq : (box27686_30_gram2663_run0.bind (run row27686Orientation.signs 19 0x86b996b898b69675978387a186217621984086b996b861a596a38193827380739843635287a1)) = box27686_30_gram2663_run32 := by decide +kernel

private theorem box27686_30_gram2663_run : box27686_30_gram2662_left.bind (run row27686Orientation.signs 51 0x86b996b898b69675978387a186217621984086b996b861a596a38193827380739843635287a184a19571a6218621a940974061a58193a27382735273a6537653984391439043635284715371403132a043a7a67587a38193527375a182a1a471a371a0519840) = box27686_30_gram2663_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86b996b898b69675978387a186217621984086b996b861a596a38193827380739843635287a184a19571a6218621a940974061a58193a27382735273a6537653984391439043635284715371403132a043a7a67587a38193527375a182a1a471a371a0519840 box27686_30_gram2663_run0_eq (box27686_30_gram2663_run32_eq)

def box27686_30_gram2663 : Tree 12 := .close 51 0x86b996b898b69675978387a186217621984086b996b861a596a38193827380739843635287a184a19571a6218621a940974061a58193a27382735273a6537653984391439043635284715371403132a043a7a67587a38193527375a182a1a471a371a0519840
private theorem box27686_30_gram2663_checked : box27686_30_gram2663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2662_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2663_run (by decide +kernel)

private def box27686_30_gram2664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2662_right.bind (run row27686Orientation.signs 32 0x409884a798b687329671826186217621984086b996b896756175807387a196718621762132a0984061a595718471a0519741a62161a58193a27382738073a653765398439143904363528471537143a787a3527375a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2664_run0 : Option (Grid 12) := box27686_30_gram2664_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2664_run0_eq : (box27686_30_gram2662_right.bind (run row27686Orientation.signs 32 0x409884a798b687329671826186217621984086b996b896756175807387a196718621762132a0984061a595718471a0519741a62161a58193a27382738073a653765398439143904363528471537143a787a3527375a182a1a471a371)) = box27686_30_gram2664_run0 := by decide +kernel

private def box27686_30_gram2664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2664_run0.bind (run row27686Orientation.signs 14 0x409884a798b687329671826186217621984086b996b8967561758073))).map Grid.toRows)
private def box27686_30_gram2664_run32 : Option (Grid 12) := box27686_30_gram2664_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2664_run32_eq : (box27686_30_gram2664_run0.bind (run row27686Orientation.signs 14 0x409884a798b687329671826186217621984086b996b8967561758073)) = box27686_30_gram2664_run32 := by decide +kernel

private theorem box27686_30_gram2664_run : box27686_30_gram2662_right.bind (run row27686Orientation.signs 46 0x409884a798b687329671826186217621984086b996b896756175807387a196718621762132a0984061a595718471a0519741a62161a58193a27382738073a653765398439143904363528471537143a787a3527375a182a1a471a371) = box27686_30_gram2664_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409884a798b687329671826186217621984086b996b896756175807387a196718621762132a0984061a595718471a0519741a62161a58193a27382738073a653765398439143904363528471537143a787a3527375a182a1a471a371 box27686_30_gram2664_run0_eq (box27686_30_gram2664_run32_eq)

def box27686_30_gram2664 : Tree 12 := .close 46 0x409884a798b687329671826186217621984086b996b896756175807387a196718621762132a0984061a595718471a0519741a62161a58193a27382738073a653765398439143904363528471537143a787a3527375a182a1a471a371
private theorem box27686_30_gram2664_checked : box27686_30_gram2664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2662_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2664_run (by decide +kernel)

def box27686_30_gram2662 : Tree 12 := .split 23 0x847184a7819387a198408493819398402173807391439043637250314031327084a743a787a3a371537197317031 1 10 (136536296550634) box27686_30_gram2663 box27686_30_gram2664
private theorem box27686_30_gram2662_checked : box27686_30_gram2662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2658_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2662_run box27686_30_gram2662_left_eq box27686_30_gram2662_right_eq box27686_30_gram2663_checked box27686_30_gram2664_checked

def box27686_30_gram2658 : Tree 12 := .split 8 0x76536372a675507375a1a47163717031 3 7 (62869152204140) box27686_30_gram2659 box27686_30_gram2662
private theorem box27686_30_gram2658_checked : box27686_30_gram2658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2657_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2658_run box27686_30_gram2658_left_eq box27686_30_gram2658_right_eq box27686_30_gram2659_checked box27686_30_gram2662_checked

private def box27686_30_gram2665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2657_right.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram2665_run0 : Option (Grid 12) := box27686_30_gram2665_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2665_run0_eq : (box27686_30_gram2657_right.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031)) = box27686_30_gram2665_run0 := by decide +kernel

private theorem box27686_30_gram2665_run : box27686_30_gram2657_right.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031) = box27686_30_gram2665_run0 :=
  box27686_30_gram2665_run0_eq

private def box27686_30_gram2665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2665_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2665_left : Option (Grid 12) := box27686_30_gram2665_leftRows.map Grid.ofRows
private theorem box27686_30_gram2665_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2665_run0 0 0 3 7 (62869152204140) false = box27686_30_gram2665_left := by decide +kernel

private def box27686_30_gram2665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2665_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2665_right : Option (Grid 12) := box27686_30_gram2665_rightRows.map Grid.ofRows
private theorem box27686_30_gram2665_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2665_run0 0 0 3 7 (62869152204140) true = box27686_30_gram2665_right := by decide +kernel

private def box27686_30_gram2666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2665_left.bind (run row27686Orientation.signs 26 0x7621617576216175762161759731762161a52173a65376539143904363524031327043a75273a073a072a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2666_run0 : Option (Grid 12) := box27686_30_gram2666_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2666_run0_eq : (box27686_30_gram2665_left.bind (run row27686Orientation.signs 26 0x7621617576216175762161759731762161a52173a65376539143904363524031327043a75273a073a072a3715371437170313270)) = box27686_30_gram2666_run0 := by decide +kernel

private theorem box27686_30_gram2666_run : box27686_30_gram2665_left.bind (run row27686Orientation.signs 26 0x7621617576216175762161759731762161a52173a65376539143904363524031327043a75273a073a072a3715371437170313270) = box27686_30_gram2666_run0 :=
  box27686_30_gram2666_run0_eq

private def box27686_30_gram2666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2666_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2666_left : Option (Grid 12) := box27686_30_gram2666_leftRows.map Grid.ofRows
private theorem box27686_30_gram2666_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2666_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2666_left := by decide +kernel

private def box27686_30_gram2666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2666_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2666_right : Option (Grid 12) := box27686_30_gram2666_rightRows.map Grid.ofRows
private theorem box27686_30_gram2666_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2666_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2666_right := by decide +kernel

private def box27686_30_gram2667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2666_left.bind (run row27686Orientation.signs 28 0x96b898b69671973186217621984086b984938193827380739143904396718471984084a743a7617587a380a3807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2667_run0 : Option (Grid 12) := box27686_30_gram2667_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2667_run0_eq : (box27686_30_gram2666_left.bind (run row27686Orientation.signs 28 0x96b898b69671973186217621984086b984938193827380739143904396718471984084a743a7617587a380a3807387a175a182a1a471a371)) = box27686_30_gram2667_run0 := by decide +kernel

private theorem box27686_30_gram2667_run : box27686_30_gram2666_left.bind (run row27686Orientation.signs 28 0x96b898b69671973186217621984086b984938193827380739143904396718471984084a743a7617587a380a3807387a175a182a1a471a371) = box27686_30_gram2667_run0 :=
  box27686_30_gram2667_run0_eq

def box27686_30_gram2667 : Tree 12 := .close 28 0x96b898b69671973186217621984086b984938193827380739143904396718471984084a743a7617587a380a3807387a175a182a1a471a371
private theorem box27686_30_gram2667_checked : box27686_30_gram2667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2666_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2667_run (by decide +kernel)

private def box27686_30_gram2668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2666_right.bind (run row27686Orientation.signs 32 0x1063618260826372807260727681826186b963b996b8b39898b661a581939671a62186217621984086b996b884a798b661a58173807387a19671705197315031a62186217621984086b961a58273817380735073914396715371a6217621984084a743a7617587a380a3a273a073807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2668_run0 : Option (Grid 12) := box27686_30_gram2668_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2668_run0_eq : (box27686_30_gram2666_right.bind (run row27686Orientation.signs 32 0x1063618260826372807260727681826186b963b996b8b39898b661a581939671a62186217621984086b996b884a798b661a58173807387a19671705197315031a62186217621984086b961a58273817380735073914396715371a6217621984084a743a7617587a380a3a273a073807387a175a182a1a471a371)) = box27686_30_gram2668_run0 := by decide +kernel

private def box27686_30_gram2668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2668_run0.bind (run row27686Orientation.signs 29 0x1063618260826372807260727681826186b963b996b8b39898b661a581939671a62186217621984086b996b884a798b661a58173807387a19671))).map Grid.toRows)
private def box27686_30_gram2668_run32 : Option (Grid 12) := box27686_30_gram2668_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2668_run32_eq : (box27686_30_gram2668_run0.bind (run row27686Orientation.signs 29 0x1063618260826372807260727681826186b963b996b8b39898b661a581939671a62186217621984086b996b884a798b661a58173807387a19671)) = box27686_30_gram2668_run32 := by decide +kernel

private theorem box27686_30_gram2668_run : box27686_30_gram2666_right.bind (run row27686Orientation.signs 61 0x1063618260826372807260727681826186b963b996b8b39898b661a581939671a62186217621984086b996b884a798b661a58173807387a19671705197315031a62186217621984086b961a58273817380735073914396715371a6217621984084a743a7617587a380a3a273a073807387a175a182a1a471a371) = box27686_30_gram2668_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x1063618260826372807260727681826186b963b996b8b39898b661a581939671a62186217621984086b996b884a798b661a58173807387a19671705197315031a62186217621984086b961a58273817380735073914396715371a6217621984084a743a7617587a380a3a273a073807387a175a182a1a471a371 box27686_30_gram2668_run0_eq (box27686_30_gram2668_run32_eq)

def box27686_30_gram2668 : Tree 12 := .close 61 0x1063618260826372807260727681826186b963b996b8b39898b661a581939671a62186217621984086b996b884a798b661a58173807387a19671705197315031a62186217621984086b961a58273817380735073914396715371a6217621984084a743a7617587a380a3a273a073807387a175a182a1a471a371
private theorem box27686_30_gram2668_checked : box27686_30_gram2668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2666_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2668_run (by decide +kernel)

def box27686_30_gram2666 : Tree 12 := .split 26 0x7621617576216175762161759731762161a52173a65376539143904363524031327043a75273a073a072a3715371437170313270 1 10 (136536296550634) box27686_30_gram2667 box27686_30_gram2668
private theorem box27686_30_gram2666_checked : box27686_30_gram2666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2665_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2666_run box27686_30_gram2666_left_eq box27686_30_gram2666_right_eq box27686_30_gram2667_checked box27686_30_gram2668_checked

private def box27686_30_gram2669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2665_right.bind (run row27686Orientation.signs 21 0x6175762161a59731a62161a5a2732173a6537653914363524031327043a787a35273a371537143717031))).map Grid.toRows)
private def box27686_30_gram2669_run0 : Option (Grid 12) := box27686_30_gram2669_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2669_run0_eq : (box27686_30_gram2665_right.bind (run row27686Orientation.signs 21 0x6175762161a59731a62161a5a2732173a6537653914363524031327043a787a35273a371537143717031)) = box27686_30_gram2669_run0 := by decide +kernel

private theorem box27686_30_gram2669_run : box27686_30_gram2665_right.bind (run row27686Orientation.signs 21 0x6175762161a59731a62161a5a2732173a6537653914363524031327043a787a35273a371537143717031) = box27686_30_gram2669_run0 :=
  box27686_30_gram2669_run0_eq

private def box27686_30_gram2669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2669_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2669_left : Option (Grid 12) := box27686_30_gram2669_leftRows.map Grid.ofRows
private theorem box27686_30_gram2669_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2669_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2669_left := by decide +kernel

private def box27686_30_gram2669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2669_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2669_right : Option (Grid 12) := box27686_30_gram2669_rightRows.map Grid.ofRows
private theorem box27686_30_gram2669_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2669_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2669_right := by decide +kernel

private def box27686_30_gram2670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2669_left.bind (run row27686Orientation.signs 27 0x96b898b69843967184719731862186b96175849381938273914396717621984084a743a7617587a3807387a175a182a1a471a3717621))).map Grid.toRows)
private def box27686_30_gram2670_run0 : Option (Grid 12) := box27686_30_gram2670_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2670_run0_eq : (box27686_30_gram2669_left.bind (run row27686Orientation.signs 27 0x96b898b69843967184719731862186b96175849381938273914396717621984084a743a7617587a3807387a175a182a1a471a3717621)) = box27686_30_gram2670_run0 := by decide +kernel

private theorem box27686_30_gram2670_run : box27686_30_gram2669_left.bind (run row27686Orientation.signs 27 0x96b898b69843967184719731862186b96175849381938273914396717621984084a743a7617587a3807387a175a182a1a471a3717621) = box27686_30_gram2670_run0 :=
  box27686_30_gram2670_run0_eq

def box27686_30_gram2670 : Tree 12 := .close 27 0x96b898b69843967184719731862186b96175849381938273914396717621984084a743a7617587a3807387a175a182a1a471a3717621
private theorem box27686_30_gram2670_checked : box27686_30_gram2670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2669_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2670_run (by decide +kernel)

private def box27686_30_gram2671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2669_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b6617581939671973186217621984086b9617581938273807391439043967140317621984084a743a7617587a3807387a175a182a1a471a3717621))).map Grid.toRows)
private def box27686_30_gram2671_run0 : Option (Grid 12) := box27686_30_gram2671_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2671_run0_eq : (box27686_30_gram2669_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b6617581939671973186217621984086b9617581938273807391439043967140317621984084a743a7617587a3807387a175a182a1a471a3717621)) = box27686_30_gram2671_run0 := by decide +kernel

private def box27686_30_gram2671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2671_run0.bind (run row27686Orientation.signs 9 0x409884a798b687a3a3828732967182618621))).map Grid.toRows)
private def box27686_30_gram2671_run32 : Option (Grid 12) := box27686_30_gram2671_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2671_run32_eq : (box27686_30_gram2671_run0.bind (run row27686Orientation.signs 9 0x409884a798b687a3a3828732967182618621)) = box27686_30_gram2671_run32 := by decide +kernel

private theorem box27686_30_gram2671_run : box27686_30_gram2669_right.bind (run row27686Orientation.signs 41 0x409884a798b687a3a382873296718261862186b996b898b6617581939671973186217621984086b9617581938273807391439043967140317621984084a743a7617587a3807387a175a182a1a471a3717621) = box27686_30_gram2671_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x409884a798b687a3a382873296718261862186b996b898b6617581939671973186217621984086b9617581938273807391439043967140317621984084a743a7617587a3807387a175a182a1a471a3717621 box27686_30_gram2671_run0_eq (box27686_30_gram2671_run32_eq)

def box27686_30_gram2671 : Tree 12 := .close 41 0x409884a798b687a3a382873296718261862186b996b898b6617581939671973186217621984086b9617581938273807391439043967140317621984084a743a7617587a3807387a175a182a1a471a3717621
private theorem box27686_30_gram2671_checked : box27686_30_gram2671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2669_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2671_run (by decide +kernel)

def box27686_30_gram2669 : Tree 12 := .split 21 0x6175762161a59731a62161a5a2732173a6537653914363524031327043a787a35273a371537143717031 1 10 (136536296550634) box27686_30_gram2670 box27686_30_gram2671
private theorem box27686_30_gram2669_checked : box27686_30_gram2669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2665_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2669_run box27686_30_gram2669_left_eq box27686_30_gram2669_right_eq box27686_30_gram2670_checked box27686_30_gram2671_checked

def box27686_30_gram2665 : Tree 12 := .split 7 0x6372327043a775a1a471a3717031 3 7 (62869152204140) box27686_30_gram2666 box27686_30_gram2669
private theorem box27686_30_gram2665_checked : box27686_30_gram2665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2657_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2665_run box27686_30_gram2665_left_eq box27686_30_gram2665_right_eq box27686_30_gram2666_checked box27686_30_gram2669_checked

def box27686_30_gram2657 : Tree 12 := .split 0 0x0 1 7 (-62734214503372) box27686_30_gram2658 box27686_30_gram2665
theorem box27686_30_gram2657_checked : box27686_30_gram2657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2645_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2657_run box27686_30_gram2657_left_eq box27686_30_gram2657_right_eq box27686_30_gram2658_checked box27686_30_gram2665_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
