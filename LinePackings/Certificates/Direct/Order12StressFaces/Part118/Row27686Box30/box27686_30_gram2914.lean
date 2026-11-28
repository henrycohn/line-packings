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
private theorem box27686_30_gram2914_run : box27686_30_gram2898_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2898_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2898_right

private def box27686_30_gram2914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2898_right 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2914_left : Option (Grid 12) := box27686_30_gram2914_leftRows.map Grid.ofRows
private theorem box27686_30_gram2914_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2898_right 0 0 1 7 (-62734214503372) false = box27686_30_gram2914_left := by decide +kernel

private def box27686_30_gram2914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2898_right 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2914_right : Option (Grid 12) := box27686_30_gram2914_rightRows.map Grid.ofRows
private theorem box27686_30_gram2914_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2898_right 0 0 1 7 (-62734214503372) true = box27686_30_gram2914_right := by decide +kernel

private def box27686_30_gram2915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2914_left.bind (run row27686Orientation.signs 13 0x9840403184a743a787a38073507375a1a471a371637197317031))).map Grid.toRows)
private def box27686_30_gram2915_run0 : Option (Grid 12) := box27686_30_gram2915_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2915_run0_eq : (box27686_30_gram2914_left.bind (run row27686Orientation.signs 13 0x9840403184a743a787a38073507375a1a471a371637197317031)) = box27686_30_gram2915_run0 := by decide +kernel

private theorem box27686_30_gram2915_run : box27686_30_gram2914_left.bind (run row27686Orientation.signs 13 0x9840403184a743a787a38073507375a1a471a371637197317031) = box27686_30_gram2915_run0 :=
  box27686_30_gram2915_run0_eq

private def box27686_30_gram2915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2915_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram2915_left : Option (Grid 12) := box27686_30_gram2915_leftRows.map Grid.ofRows
private theorem box27686_30_gram2915_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2915_run0 0 0 3 7 (74600751203487) false = box27686_30_gram2915_left := by decide +kernel

private def box27686_30_gram2915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2915_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram2915_right : Option (Grid 12) := box27686_30_gram2915_rightRows.map Grid.ofRows
private theorem box27686_30_gram2915_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2915_run0 0 0 3 7 (74600751203487) true = box27686_30_gram2915_right := by decide +kernel

private def box27686_30_gram2916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2915_left.bind (run row27686Orientation.signs 21 0x81939840847181939840807384932173914390436372503140313270974084a743a787a3a37153717031))).map Grid.toRows)
private def box27686_30_gram2916_run0 : Option (Grid 12) := box27686_30_gram2916_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2916_run0_eq : (box27686_30_gram2915_left.bind (run row27686Orientation.signs 21 0x81939840847181939840807384932173914390436372503140313270974084a743a787a3a37153717031)) = box27686_30_gram2916_run0 := by decide +kernel

private theorem box27686_30_gram2916_run : box27686_30_gram2915_left.bind (run row27686Orientation.signs 21 0x81939840847181939840807384932173914390436372503140313270974084a743a787a3a37153717031) = box27686_30_gram2916_run0 :=
  box27686_30_gram2916_run0_eq

private def box27686_30_gram2916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2916_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2916_left : Option (Grid 12) := box27686_30_gram2916_leftRows.map Grid.ofRows
private theorem box27686_30_gram2916_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2916_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2916_left := by decide +kernel

private def box27686_30_gram2916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2916_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2916_right : Option (Grid 12) := box27686_30_gram2916_rightRows.map Grid.ofRows
private theorem box27686_30_gram2916_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2916_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2916_right := by decide +kernel

private def box27686_30_gram2917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2916_left.bind (run row27686Orientation.signs 32 0x409898b6967595718621762186b996b861a596a397838273807376539843635287a184a1a6218621a940974061a58193a27382735273a653984391439043635287a15371403132a084a743a7a67581939873527387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2917_run0 : Option (Grid 12) := box27686_30_gram2917_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2917_run0_eq : (box27686_30_gram2916_left.bind (run row27686Orientation.signs 32 0x409898b6967595718621762186b996b861a596a397838273807376539843635287a184a1a6218621a940974061a58193a27382735273a653984391439043635287a15371403132a084a743a7a67581939873527387a175a182a1a471a371a051)) = box27686_30_gram2917_run0 := by decide +kernel

private def box27686_30_gram2917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2917_run0.bind (run row27686Orientation.signs 16 0x409898b6967595718621762186b996b861a596a3978382738073765398436352))).map Grid.toRows)
private def box27686_30_gram2917_run32 : Option (Grid 12) := box27686_30_gram2917_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2917_run32_eq : (box27686_30_gram2917_run0.bind (run row27686Orientation.signs 16 0x409898b6967595718621762186b996b861a596a3978382738073765398436352)) = box27686_30_gram2917_run32 := by decide +kernel

private theorem box27686_30_gram2917_run : box27686_30_gram2916_left.bind (run row27686Orientation.signs 48 0x409898b6967595718621762186b996b861a596a397838273807376539843635287a184a1a6218621a940974061a58193a27382735273a653984391439043635287a15371403132a084a743a7a67581939873527387a175a182a1a471a371a051) = box27686_30_gram2917_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409898b6967595718621762186b996b861a596a397838273807376539843635287a184a1a6218621a940974061a58193a27382735273a653984391439043635287a15371403132a084a743a7a67581939873527387a175a182a1a471a371a051 box27686_30_gram2917_run0_eq (box27686_30_gram2917_run32_eq)

def box27686_30_gram2917 : Tree 12 := .close 48 0x409898b6967595718621762186b996b861a596a397838273807376539843635287a184a1a6218621a940974061a58193a27382735273a653984391439043635287a15371403132a084a743a7a67581939873527387a175a182a1a471a371a051
private theorem box27686_30_gram2917_checked : box27686_30_gram2917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2916_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2917_run (by decide +kernel)

private def box27686_30_gram2918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2916_right.bind (run row27686Orientation.signs 32 0x862121a086b996b898b6967561758193a2738273984387a184a1957184718621762132a021a0974061a581938273984387a18471a05190315031a62161a58193a273a653765398439143635284715371403132a043a787a3527375a182a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2918_run0 : Option (Grid 12) := box27686_30_gram2918_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2918_run0_eq : (box27686_30_gram2916_right.bind (run row27686Orientation.signs 32 0x862121a086b996b898b6967561758193a2738273984387a184a1957184718621762132a021a0974061a581938273984387a18471a05190315031a62161a58193a273a653765398439143635284715371403132a043a787a3527375a182a1a471a371a051)) = box27686_30_gram2918_run0 := by decide +kernel

private def box27686_30_gram2918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2918_run0.bind (run row27686Orientation.signs 18 0x862121a086b996b898b6967561758193a2738273984387a184a1957184718621762132a0))).map Grid.toRows)
private def box27686_30_gram2918_run32 : Option (Grid 12) := box27686_30_gram2918_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2918_run32_eq : (box27686_30_gram2918_run0.bind (run row27686Orientation.signs 18 0x862121a086b996b898b6967561758193a2738273984387a184a1957184718621762132a0)) = box27686_30_gram2918_run32 := by decide +kernel

private theorem box27686_30_gram2918_run : box27686_30_gram2916_right.bind (run row27686Orientation.signs 50 0x862121a086b996b898b6967561758193a2738273984387a184a1957184718621762132a021a0974061a581938273984387a18471a05190315031a62161a58193a273a653765398439143635284715371403132a043a787a3527375a182a1a471a371a051) = box27686_30_gram2918_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x862121a086b996b898b6967561758193a2738273984387a184a1957184718621762132a021a0974061a581938273984387a18471a05190315031a62161a58193a273a653765398439143635284715371403132a043a787a3527375a182a1a471a371a051 box27686_30_gram2918_run0_eq (box27686_30_gram2918_run32_eq)

def box27686_30_gram2918 : Tree 12 := .close 50 0x862121a086b996b898b6967561758193a2738273984387a184a1957184718621762132a021a0974061a581938273984387a18471a05190315031a62161a58193a273a653765398439143635284715371403132a043a787a3527375a182a1a471a371a051
private theorem box27686_30_gram2918_checked : box27686_30_gram2918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2916_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2918_run (by decide +kernel)

def box27686_30_gram2916 : Tree 12 := .split 21 0x81939840847181939840807384932173914390436372503140313270974084a743a787a3a37153717031 1 10 (136536296550634) box27686_30_gram2917 box27686_30_gram2918
private theorem box27686_30_gram2916_checked : box27686_30_gram2916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2915_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2916_run box27686_30_gram2916_left_eq box27686_30_gram2916_right_eq box27686_30_gram2917_checked box27686_30_gram2918_checked

private def box27686_30_gram2919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2915_right.bind (run row27686Orientation.signs 29 0x819398436372847184a0984084938193217380737653914390436372a05140313270984084a743a787a380a38493a073a3716371537132717031))).map Grid.toRows)
private def box27686_30_gram2919_run0 : Option (Grid 12) := box27686_30_gram2919_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2919_run0_eq : (box27686_30_gram2915_right.bind (run row27686Orientation.signs 29 0x819398436372847184a0984084938193217380737653914390436372a05140313270984084a743a787a380a38493a073a3716371537132717031)) = box27686_30_gram2919_run0 := by decide +kernel

private theorem box27686_30_gram2919_run : box27686_30_gram2915_right.bind (run row27686Orientation.signs 29 0x819398436372847184a0984084938193217380737653914390436372a05140313270984084a743a787a380a38493a073a3716371537132717031) = box27686_30_gram2919_run0 :=
  box27686_30_gram2919_run0_eq

private def box27686_30_gram2919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2919_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2919_left : Option (Grid 12) := box27686_30_gram2919_leftRows.map Grid.ofRows
private theorem box27686_30_gram2919_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2919_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2919_left := by decide +kernel

private def box27686_30_gram2919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2919_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2919_right : Option (Grid 12) := box27686_30_gram2919_rightRows.map Grid.ofRows
private theorem box27686_30_gram2919_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2919_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2919_right := by decide +kernel

private def box27686_30_gram2920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2919_left.bind (run row27686Orientation.signs 32 0x98b6967595718621762121a09840974086b996b861a596a397838273807376539843635287a184a1a0515031a6218621a94061a5849381935273a65398439143904363525371403184a043a7a675a27382735273807387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2920_run0 : Option (Grid 12) := box27686_30_gram2920_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2920_run0_eq : (box27686_30_gram2919_left.bind (run row27686Orientation.signs 32 0x98b6967595718621762121a09840974086b996b861a596a397838273807376539843635287a184a1a0515031a6218621a94061a5849381935273a65398439143904363525371403184a043a7a675a27382735273807387a175a182a1a471a371a051)) = box27686_30_gram2920_run0 := by decide +kernel

private def box27686_30_gram2920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2920_run0.bind (run row27686Orientation.signs 17 0x98b6967595718621762121a09840974086b996b861a596a397838273807376539843))).map Grid.toRows)
private def box27686_30_gram2920_run32 : Option (Grid 12) := box27686_30_gram2920_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2920_run32_eq : (box27686_30_gram2920_run0.bind (run row27686Orientation.signs 17 0x98b6967595718621762121a09840974086b996b861a596a397838273807376539843)) = box27686_30_gram2920_run32 := by decide +kernel

private theorem box27686_30_gram2920_run : box27686_30_gram2919_left.bind (run row27686Orientation.signs 49 0x98b6967595718621762121a09840974086b996b861a596a397838273807376539843635287a184a1a0515031a6218621a94061a5849381935273a65398439143904363525371403184a043a7a675a27382735273807387a175a182a1a471a371a051) = box27686_30_gram2920_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b6967595718621762121a09840974086b996b861a596a397838273807376539843635287a184a1a0515031a6218621a94061a5849381935273a65398439143904363525371403184a043a7a675a27382735273807387a175a182a1a471a371a051 box27686_30_gram2920_run0_eq (box27686_30_gram2920_run32_eq)

def box27686_30_gram2920 : Tree 12 := .close 49 0x98b6967595718621762121a09840974086b996b861a596a397838273807376539843635287a184a1a0515031a6218621a94061a5849381935273a65398439143904363525371403184a043a7a675a27382735273807387a175a182a1a471a371a051
private theorem box27686_30_gram2920_checked : box27686_30_gram2920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2919_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2920_run (by decide +kernel)

private def box27686_30_gram2921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2919_right.bind (run row27686Orientation.signs 32 0x98b6984384a1967184718621762186b9967561758273984387a1957184717621974061a58193a653765391439043635253714031984043a7527387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram2921_run0 : Option (Grid 12) := box27686_30_gram2921_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2921_run0_eq : (box27686_30_gram2919_right.bind (run row27686Orientation.signs 32 0x98b6984384a1967184718621762186b9967561758273984387a1957184717621974061a58193a653765391439043635253714031984043a7527387a175a1a471a371)) = box27686_30_gram2921_run0 := by decide +kernel

private def box27686_30_gram2921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2921_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_30_gram2921_run32 : Option (Grid 12) := box27686_30_gram2921_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2921_run32_eq : (box27686_30_gram2921_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_30_gram2921_run32 := by decide +kernel

private theorem box27686_30_gram2921_run : box27686_30_gram2919_right.bind (run row27686Orientation.signs 33 0x98b6984384a1967184718621762186b9967561758273984387a1957184717621974061a58193a653765391439043635253714031984043a7527387a175a1a471a371) = box27686_30_gram2921_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b6984384a1967184718621762186b9967561758273984387a1957184717621974061a58193a653765391439043635253714031984043a7527387a175a1a471a371 box27686_30_gram2921_run0_eq (box27686_30_gram2921_run32_eq)

def box27686_30_gram2921 : Tree 12 := .close 33 0x98b6984384a1967184718621762186b9967561758273984387a1957184717621974061a58193a653765391439043635253714031984043a7527387a175a1a471a371
private theorem box27686_30_gram2921_checked : box27686_30_gram2921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2919_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2921_run (by decide +kernel)

def box27686_30_gram2919 : Tree 12 := .split 29 0x819398436372847184a0984084938193217380737653914390436372a05140313270984084a743a787a380a38493a073a3716371537132717031 1 10 (136536296550634) box27686_30_gram2920 box27686_30_gram2921
private theorem box27686_30_gram2919_checked : box27686_30_gram2919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2915_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2919_run box27686_30_gram2919_left_eq box27686_30_gram2919_right_eq box27686_30_gram2920_checked box27686_30_gram2921_checked

def box27686_30_gram2915 : Tree 12 := .split 13 0x9840403184a743a787a38073507375a1a471a371637197317031 3 7 (74600751203487) box27686_30_gram2916 box27686_30_gram2919
private theorem box27686_30_gram2915_checked : box27686_30_gram2915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2914_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2915_run box27686_30_gram2915_left_eq box27686_30_gram2915_right_eq box27686_30_gram2916_checked box27686_30_gram2919_checked

private def box27686_30_gram2922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2914_right.bind (run row27686Orientation.signs 9 0x76536372327043a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram2922_run0 : Option (Grid 12) := box27686_30_gram2922_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2922_run0_eq : (box27686_30_gram2914_right.bind (run row27686Orientation.signs 9 0x76536372327043a7507375a1a471a3717031)) = box27686_30_gram2922_run0 := by decide +kernel

private theorem box27686_30_gram2922_run : box27686_30_gram2914_right.bind (run row27686Orientation.signs 9 0x76536372327043a7507375a1a471a3717031) = box27686_30_gram2922_run0 :=
  box27686_30_gram2922_run0_eq

private def box27686_30_gram2922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2922_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram2922_left : Option (Grid 12) := box27686_30_gram2922_leftRows.map Grid.ofRows
private theorem box27686_30_gram2922_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2922_run0 0 0 3 7 (74600751203487) false = box27686_30_gram2922_left := by decide +kernel

private def box27686_30_gram2922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2922_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram2922_right : Option (Grid 12) := box27686_30_gram2922_rightRows.map Grid.ofRows
private theorem box27686_30_gram2922_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2922_run0 0 0 3 7 (74600751203487) true = box27686_30_gram2922_right := by decide +kernel

private def box27686_30_gram2923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2922_left.bind (run row27686Orientation.signs 24 0x6175762161a5a62161a5a62161a5a653765363529731a2735273217391434031327043a787a36372a371537143717031))).map Grid.toRows)
private def box27686_30_gram2923_run0 : Option (Grid 12) := box27686_30_gram2923_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2923_run0_eq : (box27686_30_gram2922_left.bind (run row27686Orientation.signs 24 0x6175762161a5a62161a5a62161a5a653765363529731a2735273217391434031327043a787a36372a371537143717031)) = box27686_30_gram2923_run0 := by decide +kernel

private theorem box27686_30_gram2923_run : box27686_30_gram2922_left.bind (run row27686Orientation.signs 24 0x6175762161a5a62161a5a62161a5a653765363529731a2735273217391434031327043a787a36372a371537143717031) = box27686_30_gram2923_run0 :=
  box27686_30_gram2923_run0_eq

private def box27686_30_gram2923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2923_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2923_left : Option (Grid 12) := box27686_30_gram2923_leftRows.map Grid.ofRows
private theorem box27686_30_gram2923_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2923_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2923_left := by decide +kernel

private def box27686_30_gram2923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2923_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2923_right : Option (Grid 12) := box27686_30_gram2923_rightRows.map Grid.ofRows
private theorem box27686_30_gram2923_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2923_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2923_right := by decide +kernel

private def box27686_30_gram2924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2923_left.bind (run row27686Orientation.signs 26 0x96b898b69843967184719731862186b961758193827391437621984084a743a7617587a3807387a175a182a19671a471a3717621))).map Grid.toRows)
private def box27686_30_gram2924_run0 : Option (Grid 12) := box27686_30_gram2924_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2924_run0_eq : (box27686_30_gram2923_left.bind (run row27686Orientation.signs 26 0x96b898b69843967184719731862186b961758193827391437621984084a743a7617587a3807387a175a182a19671a471a3717621)) = box27686_30_gram2924_run0 := by decide +kernel

private theorem box27686_30_gram2924_run : box27686_30_gram2923_left.bind (run row27686Orientation.signs 26 0x96b898b69843967184719731862186b961758193827391437621984084a743a7617587a3807387a175a182a19671a471a3717621) = box27686_30_gram2924_run0 :=
  box27686_30_gram2924_run0_eq

def box27686_30_gram2924 : Tree 12 := .close 26 0x96b898b69843967184719731862186b961758193827391437621984084a743a7617587a3807387a175a182a19671a471a3717621
private theorem box27686_30_gram2924_checked : box27686_30_gram2924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2923_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2924_run (by decide +kernel)

private def box27686_30_gram2925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2923_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b6617581939671973186217621984086b961758193827380739143904396717621984084a743a7617587a3807387a175a182a1a471a3717621))).map Grid.toRows)
private def box27686_30_gram2925_run0 : Option (Grid 12) := box27686_30_gram2925_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2925_run0_eq : (box27686_30_gram2923_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b6617581939671973186217621984086b961758193827380739143904396717621984084a743a7617587a3807387a175a182a1a471a3717621)) = box27686_30_gram2925_run0 := by decide +kernel

private def box27686_30_gram2925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2925_run0.bind (run row27686Orientation.signs 5 0x60828072607276816081))).map Grid.toRows)
private def box27686_30_gram2925_run32 : Option (Grid 12) := box27686_30_gram2925_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2925_run32_eq : (box27686_30_gram2925_run0.bind (run row27686Orientation.signs 5 0x60828072607276816081)) = box27686_30_gram2925_run32 := by decide +kernel

private theorem box27686_30_gram2925_run : box27686_30_gram2923_right.bind (run row27686Orientation.signs 37 0x60828072607276816081826186b996b898b6617581939671973186217621984086b961758193827380739143904396717621984084a743a7617587a3807387a175a182a1a471a3717621) = box27686_30_gram2925_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x60828072607276816081826186b996b898b6617581939671973186217621984086b961758193827380739143904396717621984084a743a7617587a3807387a175a182a1a471a3717621 box27686_30_gram2925_run0_eq (box27686_30_gram2925_run32_eq)

def box27686_30_gram2925 : Tree 12 := .close 37 0x60828072607276816081826186b996b898b6617581939671973186217621984086b961758193827380739143904396717621984084a743a7617587a3807387a175a182a1a471a3717621
private theorem box27686_30_gram2925_checked : box27686_30_gram2925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2923_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2925_run (by decide +kernel)

def box27686_30_gram2923 : Tree 12 := .split 24 0x6175762161a5a62161a5a62161a5a653765363529731a2735273217391434031327043a787a36372a371537143717031 1 10 (136536296550634) box27686_30_gram2924 box27686_30_gram2925
private theorem box27686_30_gram2923_checked : box27686_30_gram2923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2922_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2923_run box27686_30_gram2923_left_eq box27686_30_gram2923_right_eq box27686_30_gram2924_checked box27686_30_gram2925_checked

private def box27686_30_gram2926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2922_right.bind (run row27686Orientation.signs 27 0x8193984084a0807387a18193984084a021738073914390436372a0515031403132a0327084a743a787a3a073a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram2926_run0 : Option (Grid 12) := box27686_30_gram2926_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2926_run0_eq : (box27686_30_gram2922_right.bind (run row27686Orientation.signs 27 0x8193984084a0807387a18193984084a021738073914390436372a0515031403132a0327084a743a787a3a073a072a371537143717031)) = box27686_30_gram2926_run0 := by decide +kernel

private theorem box27686_30_gram2926_run : box27686_30_gram2922_right.bind (run row27686Orientation.signs 27 0x8193984084a0807387a18193984084a021738073914390436372a0515031403132a0327084a743a787a3a073a072a371537143717031) = box27686_30_gram2926_run0 :=
  box27686_30_gram2926_run0_eq

private def box27686_30_gram2926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2926_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2926_left : Option (Grid 12) := box27686_30_gram2926_leftRows.map Grid.ofRows
private theorem box27686_30_gram2926_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2926_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2926_left := by decide +kernel

private def box27686_30_gram2926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2926_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2926_right : Option (Grid 12) := box27686_30_gram2926_rightRows.map Grid.ofRows
private theorem box27686_30_gram2926_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2926_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2926_right := by decide +kernel

private def box27686_30_gram2927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2926_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b99675617596719731762161a58493819382738073a65376539843954391436352847153719541984084a743a787a3527375a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2927_run0 : Option (Grid 12) := box27686_30_gram2927_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2927_run0_eq : (box27686_30_gram2926_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b99675617596719731762161a58493819382738073a65376539843954391436352847153719541984084a743a787a3527375a154a182a1a471a371)) = box27686_30_gram2927_run0 := by decide +kernel

private def box27686_30_gram2927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2927_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696718621))).map Grid.toRows)
private def box27686_30_gram2927_run32 : Option (Grid 12) := box27686_30_gram2927_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2927_run32_eq : (box27686_30_gram2927_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696718621)) = box27686_30_gram2927_run32 := by decide +kernel

private theorem box27686_30_gram2927_run : box27686_30_gram2926_left.bind (run row27686Orientation.signs 37 0x86b996b898b6967186217621984086b99675617596719731762161a58493819382738073a65376539843954391436352847153719541984084a743a787a3527375a154a182a1a471a371) = box27686_30_gram2927_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b6967186217621984086b99675617596719731762161a58493819382738073a65376539843954391436352847153719541984084a743a787a3527375a154a182a1a471a371 box27686_30_gram2927_run0_eq (box27686_30_gram2927_run32_eq)

def box27686_30_gram2927 : Tree 12 := .close 37 0x86b996b898b6967186217621984086b99675617596719731762161a58493819382738073a65376539843954391436352847153719541984084a743a787a3527375a154a182a1a471a371
private theorem box27686_30_gram2927_checked : box27686_30_gram2927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2926_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2927_run (by decide +kernel)

private def box27686_30_gram2928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2926_right.bind (run row27686Orientation.signs 32 0x819798b697a387a3a3828732967182618621762186b996b898b6617596718621762121a0a940984086b9967561758193807387a1967195718471a0519541973150317621984061a58193a27382738073a6537653914390436352847153714031984084a743a732a787a35273807387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2928_run0 : Option (Grid 12) := box27686_30_gram2928_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2928_run0_eq : (box27686_30_gram2926_right.bind (run row27686Orientation.signs 32 0x819798b697a387a3a3828732967182618621762186b996b898b6617596718621762121a0a940984086b9967561758193807387a1967195718471a0519541973150317621984061a58193a27382738073a6537653914390436352847153714031984084a743a732a787a35273807387a175a154a182a1a471a371)) = box27686_30_gram2928_run0 := by decide +kernel

private def box27686_30_gram2928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2928_run0.bind (run row27686Orientation.signs 29 0x819798b697a387a3a3828732967182618621762186b996b898b6617596718621762121a0a940984086b9967561758193807387a1967195718471))).map Grid.toRows)
private def box27686_30_gram2928_run32 : Option (Grid 12) := box27686_30_gram2928_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2928_run32_eq : (box27686_30_gram2928_run0.bind (run row27686Orientation.signs 29 0x819798b697a387a3a3828732967182618621762186b996b898b6617596718621762121a0a940984086b9967561758193807387a1967195718471)) = box27686_30_gram2928_run32 := by decide +kernel

private theorem box27686_30_gram2928_run : box27686_30_gram2926_right.bind (run row27686Orientation.signs 61 0x819798b697a387a3a3828732967182618621762186b996b898b6617596718621762121a0a940984086b9967561758193807387a1967195718471a0519541973150317621984061a58193a27382738073a6537653914390436352847153714031984084a743a732a787a35273807387a175a154a182a1a471a371) = box27686_30_gram2928_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x819798b697a387a3a3828732967182618621762186b996b898b6617596718621762121a0a940984086b9967561758193807387a1967195718471a0519541973150317621984061a58193a27382738073a6537653914390436352847153714031984084a743a732a787a35273807387a175a154a182a1a471a371 box27686_30_gram2928_run0_eq (box27686_30_gram2928_run32_eq)

def box27686_30_gram2928 : Tree 12 := .close 61 0x819798b697a387a3a3828732967182618621762186b996b898b6617596718621762121a0a940984086b9967561758193807387a1967195718471a0519541973150317621984061a58193a27382738073a6537653914390436352847153714031984084a743a732a787a35273807387a175a154a182a1a471a371
private theorem box27686_30_gram2928_checked : box27686_30_gram2928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2926_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2928_run (by decide +kernel)

def box27686_30_gram2926 : Tree 12 := .split 27 0x8193984084a0807387a18193984084a021738073914390436372a0515031403132a0327084a743a787a3a073a072a371537143717031 1 10 (136536296550634) box27686_30_gram2927 box27686_30_gram2928
private theorem box27686_30_gram2926_checked : box27686_30_gram2926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2922_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2926_run box27686_30_gram2926_left_eq box27686_30_gram2926_right_eq box27686_30_gram2927_checked box27686_30_gram2928_checked

def box27686_30_gram2922 : Tree 12 := .split 9 0x76536372327043a7507375a1a471a3717031 3 7 (74600751203487) box27686_30_gram2923 box27686_30_gram2926
private theorem box27686_30_gram2922_checked : box27686_30_gram2922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2914_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2922_run box27686_30_gram2922_left_eq box27686_30_gram2922_right_eq box27686_30_gram2923_checked box27686_30_gram2926_checked

def box27686_30_gram2914 : Tree 12 := .split 0 0x0 1 7 (-62734214503372) box27686_30_gram2915 box27686_30_gram2922
theorem box27686_30_gram2914_checked : box27686_30_gram2914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2898_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2914_run box27686_30_gram2914_left_eq box27686_30_gram2914_right_eq box27686_30_gram2915_checked box27686_30_gram2922_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
