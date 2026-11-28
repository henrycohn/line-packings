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
private theorem box27686_31_gram2913_run : box27686_31_gram2912_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2912_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2912_left

private def box27686_31_gram2913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2912_left 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram2913_left : Option (Grid 12) := box27686_31_gram2913_leftRows.map Grid.ofRows
private theorem box27686_31_gram2913_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2912_left 0 0 1 7 (-41300402572187) false = box27686_31_gram2913_left := by decide +kernel

private def box27686_31_gram2913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2912_left 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram2913_right : Option (Grid 12) := box27686_31_gram2913_rightRows.map Grid.ofRows
private theorem box27686_31_gram2913_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2912_left 0 0 1 7 (-41300402572187) true = box27686_31_gram2913_right := by decide +kernel

private def box27686_31_gram2914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2913_left.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram2914_run0 : Option (Grid 12) := box27686_31_gram2914_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2914_run0_eq : (box27686_31_gram2913_left.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031)) = box27686_31_gram2914_run0 := by decide +kernel

private theorem box27686_31_gram2914_run : box27686_31_gram2913_left.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031) = box27686_31_gram2914_run0 :=
  box27686_31_gram2914_run0_eq

private def box27686_31_gram2914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2914_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2914_left : Option (Grid 12) := box27686_31_gram2914_leftRows.map Grid.ofRows
private theorem box27686_31_gram2914_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2914_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2914_left := by decide +kernel

private def box27686_31_gram2914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2914_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2914_right : Option (Grid 12) := box27686_31_gram2914_rightRows.map Grid.ofRows
private theorem box27686_31_gram2914_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2914_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2914_right := by decide +kernel

private def box27686_31_gram2915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2914_left.bind (run row27686Orientation.signs 25 0x76216175762161759731762161a5827381732173a653765391439043635287a14031327043a787a35273a371537143717031))).map Grid.toRows)
private def box27686_31_gram2915_run0 : Option (Grid 12) := box27686_31_gram2915_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2915_run0_eq : (box27686_31_gram2914_left.bind (run row27686Orientation.signs 25 0x76216175762161759731762161a5827381732173a653765391439043635287a14031327043a787a35273a371537143717031)) = box27686_31_gram2915_run0 := by decide +kernel

private theorem box27686_31_gram2915_run : box27686_31_gram2914_left.bind (run row27686Orientation.signs 25 0x76216175762161759731762161a5827381732173a653765391439043635287a14031327043a787a35273a371537143717031) = box27686_31_gram2915_run0 :=
  box27686_31_gram2915_run0_eq

private def box27686_31_gram2915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2915_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2915_left : Option (Grid 12) := box27686_31_gram2915_leftRows.map Grid.ofRows
private theorem box27686_31_gram2915_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2915_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2915_left := by decide +kernel

private def box27686_31_gram2915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2915_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2915_right : Option (Grid 12) := box27686_31_gram2915_rightRows.map Grid.ofRows
private theorem box27686_31_gram2915_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2915_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2915_right := by decide +kernel

private def box27686_31_gram2916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2915_left.bind (run row27686Orientation.signs 30 0x63b996b8b39898b68621984086b996b898b661758273817380739671862176216321984084a7617587a382a3a2738173807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2916_run0 : Option (Grid 12) := box27686_31_gram2916_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2916_run0_eq : (box27686_31_gram2915_left.bind (run row27686Orientation.signs 30 0x63b996b8b39898b68621984086b996b898b661758273817380739671862176216321984084a7617587a382a3a2738173807387a175a182a1a471a371)) = box27686_31_gram2916_run0 := by decide +kernel

private theorem box27686_31_gram2916_run : box27686_31_gram2915_left.bind (run row27686Orientation.signs 30 0x63b996b8b39898b68621984086b996b898b661758273817380739671862176216321984084a7617587a382a3a2738173807387a175a182a1a471a371) = box27686_31_gram2916_run0 :=
  box27686_31_gram2916_run0_eq

def box27686_31_gram2916 : Tree 12 := .close 30 0x63b996b8b39898b68621984086b996b898b661758273817380739671862176216321984084a7617587a382a3a2738173807387a175a182a1a471a371
private theorem box27686_31_gram2916_checked : box27686_31_gram2916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2915_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2916_run (by decide +kernel)

private def box27686_31_gram2917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2915_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6827396719731862176213270984086b996b884a798b6617582738173807397539143904387a19671537170519541403186217621984084a743a7617587a382a3a27381738073507387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2917_run0 : Option (Grid 12) := box27686_31_gram2917_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2917_run0_eq : (box27686_31_gram2915_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6827396719731862176213270984086b996b884a798b6617582738173807397539143904387a19671537170519541403186217621984084a743a7617587a382a3a27381738073507387a175a154a182a1a471a371)) = box27686_31_gram2917_run0 := by decide +kernel

private def box27686_31_gram2917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2917_run0.bind (run row27686Orientation.signs 14 0x826186b996b898b6827396719731862176213270984086b996b884a7))).map Grid.toRows)
private def box27686_31_gram2917_run32 : Option (Grid 12) := box27686_31_gram2917_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2917_run32_eq : (box27686_31_gram2917_run0.bind (run row27686Orientation.signs 14 0x826186b996b898b6827396719731862176213270984086b996b884a7)) = box27686_31_gram2917_run32 := by decide +kernel

private theorem box27686_31_gram2917_run : box27686_31_gram2915_right.bind (run row27686Orientation.signs 46 0x826186b996b898b6827396719731862176213270984086b996b884a798b6617582738173807397539143904387a19671537170519541403186217621984084a743a7617587a382a3a27381738073507387a175a154a182a1a471a371) = box27686_31_gram2917_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x826186b996b898b6827396719731862176213270984086b996b884a798b6617582738173807397539143904387a19671537170519541403186217621984084a743a7617587a382a3a27381738073507387a175a154a182a1a471a371 box27686_31_gram2917_run0_eq (box27686_31_gram2917_run32_eq)

def box27686_31_gram2917 : Tree 12 := .close 46 0x826186b996b898b6827396719731862176213270984086b996b884a798b6617582738173807397539143904387a19671537170519541403186217621984084a743a7617587a382a3a27381738073507387a175a154a182a1a471a371
private theorem box27686_31_gram2917_checked : box27686_31_gram2917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2915_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2917_run (by decide +kernel)

def box27686_31_gram2915 : Tree 12 := .split 25 0x76216175762161759731762161a5827381732173a653765391439043635287a14031327043a787a35273a371537143717031 1 10 (125664754436259) box27686_31_gram2916 box27686_31_gram2917
private theorem box27686_31_gram2915_checked : box27686_31_gram2915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2914_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2915_run box27686_31_gram2915_left_eq box27686_31_gram2915_right_eq box27686_31_gram2916_checked box27686_31_gram2917_checked

private def box27686_31_gram2918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2914_right.bind (run row27686Orientation.signs 31 0x762161757621617576216175817387a1762161759731762161a5827381732173a65376539143904363524031327043a787a35273a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram2918_run0 : Option (Grid 12) := box27686_31_gram2918_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2918_run0_eq : (box27686_31_gram2914_right.bind (run row27686Orientation.signs 31 0x762161757621617576216175817387a1762161759731762161a5827381732173a65376539143904363524031327043a787a35273a072a371537143717031)) = box27686_31_gram2918_run0 := by decide +kernel

private theorem box27686_31_gram2918_run : box27686_31_gram2914_right.bind (run row27686Orientation.signs 31 0x762161757621617576216175817387a1762161759731762161a5827381732173a65376539143904363524031327043a787a35273a072a371537143717031) = box27686_31_gram2918_run0 :=
  box27686_31_gram2918_run0_eq

private def box27686_31_gram2918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2918_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2918_left : Option (Grid 12) := box27686_31_gram2918_leftRows.map Grid.ofRows
private theorem box27686_31_gram2918_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2918_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2918_left := by decide +kernel

private def box27686_31_gram2918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2918_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2918_right : Option (Grid 12) := box27686_31_gram2918_rightRows.map Grid.ofRows
private theorem box27686_31_gram2918_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2918_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2918_right := by decide +kernel

private def box27686_31_gram2919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2918_left.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b996b884a798b6617582738173807397539143904387a1967153719541403186217621984084a743a7617587a382a3a2738173807387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2919_run0 : Option (Grid 12) := box27686_31_gram2919_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2919_run0_eq : (box27686_31_gram2918_left.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b996b884a798b6617582738173807397539143904387a1967153719541403186217621984084a743a7617587a382a3a2738173807387a175a154a182a1a471a371)) = box27686_31_gram2919_run0 := by decide +kernel

private def box27686_31_gram2919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2919_run0.bind (run row27686Orientation.signs 8 0x96b898b69671973186217621984086b9))).map Grid.toRows)
private def box27686_31_gram2919_run32 : Option (Grid 12) := box27686_31_gram2919_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2919_run32_eq : (box27686_31_gram2919_run0.bind (run row27686Orientation.signs 8 0x96b898b69671973186217621984086b9)) = box27686_31_gram2919_run32 := by decide +kernel

private theorem box27686_31_gram2919_run : box27686_31_gram2918_left.bind (run row27686Orientation.signs 40 0x96b898b69671973186217621984086b996b884a798b6617582738173807397539143904387a1967153719541403186217621984084a743a7617587a382a3a2738173807387a175a154a182a1a471a371) = box27686_31_gram2919_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x96b898b69671973186217621984086b996b884a798b6617582738173807397539143904387a1967153719541403186217621984084a743a7617587a382a3a2738173807387a175a154a182a1a471a371 box27686_31_gram2919_run0_eq (box27686_31_gram2919_run32_eq)

def box27686_31_gram2919 : Tree 12 := .close 40 0x96b898b69671973186217621984086b996b884a798b6617582738173807397539143904387a1967153719541403186217621984084a743a7617587a382a3a2738173807387a175a154a182a1a471a371
private theorem box27686_31_gram2919_checked : box27686_31_gram2919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2918_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2919_run (by decide +kernel)

private def box27686_31_gram2920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2918_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984086b996b884a798b66175827381732173807397539143904387a196715371954140318621762132a0984084a743a7617587a382a3a2738173a073807387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2920_run0 : Option (Grid 12) := box27686_31_gram2920_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2920_run0_eq : (box27686_31_gram2918_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984086b996b884a798b66175827381732173807397539143904387a196715371954140318621762132a0984084a743a7617587a382a3a2738173a073807387a175a154a182a1a471a371)) = box27686_31_gram2920_run0 := by decide +kernel

private def box27686_31_gram2920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2920_run0.bind (run row27686Orientation.signs 12 0x86b996b898b69671973186217621984086b996b884a798b6))).map Grid.toRows)
private def box27686_31_gram2920_run32 : Option (Grid 12) := box27686_31_gram2920_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2920_run32_eq : (box27686_31_gram2920_run0.bind (run row27686Orientation.signs 12 0x86b996b898b69671973186217621984086b996b884a798b6)) = box27686_31_gram2920_run32 := by decide +kernel

private theorem box27686_31_gram2920_run : box27686_31_gram2918_right.bind (run row27686Orientation.signs 44 0x86b996b898b69671973186217621984086b996b884a798b66175827381732173807397539143904387a196715371954140318621762132a0984084a743a7617587a382a3a2738173a073807387a175a154a182a1a471a371) = box27686_31_gram2920_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b69671973186217621984086b996b884a798b66175827381732173807397539143904387a196715371954140318621762132a0984084a743a7617587a382a3a2738173a073807387a175a154a182a1a471a371 box27686_31_gram2920_run0_eq (box27686_31_gram2920_run32_eq)

def box27686_31_gram2920 : Tree 12 := .close 44 0x86b996b898b69671973186217621984086b996b884a798b66175827381732173807397539143904387a196715371954140318621762132a0984084a743a7617587a382a3a2738173a073807387a175a154a182a1a471a371
private theorem box27686_31_gram2920_checked : box27686_31_gram2920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2918_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2920_run (by decide +kernel)

def box27686_31_gram2918 : Tree 12 := .split 31 0x762161757621617576216175817387a1762161759731762161a5827381732173a65376539143904363524031327043a787a35273a072a371537143717031 1 10 (125664754436259) box27686_31_gram2919 box27686_31_gram2920
private theorem box27686_31_gram2918_checked : box27686_31_gram2918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2914_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2918_run box27686_31_gram2918_left_eq box27686_31_gram2918_right_eq box27686_31_gram2919_checked box27686_31_gram2920_checked

def box27686_31_gram2914 : Tree 12 := .split 7 0x6372327043a775a1a471a3717031 3 7 (63243988010995) box27686_31_gram2915 box27686_31_gram2918
private theorem box27686_31_gram2914_checked : box27686_31_gram2914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2913_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2914_run box27686_31_gram2914_left_eq box27686_31_gram2914_right_eq box27686_31_gram2915_checked box27686_31_gram2918_checked

private def box27686_31_gram2921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2913_right.bind (run row27686Orientation.signs 16 0x61a5a65376536352527353713270632032102173607275a1a471547143717031))).map Grid.toRows)
private def box27686_31_gram2921_run0 : Option (Grid 12) := box27686_31_gram2921_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2921_run0_eq : (box27686_31_gram2913_right.bind (run row27686Orientation.signs 16 0x61a5a65376536352527353713270632032102173607275a1a471547143717031)) = box27686_31_gram2921_run0 := by decide +kernel

private theorem box27686_31_gram2921_run : box27686_31_gram2913_right.bind (run row27686Orientation.signs 16 0x61a5a65376536352527353713270632032102173607275a1a471547143717031) = box27686_31_gram2921_run0 :=
  box27686_31_gram2921_run0_eq

private def box27686_31_gram2921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2921_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2921_left : Option (Grid 12) := box27686_31_gram2921_leftRows.map Grid.ofRows
private theorem box27686_31_gram2921_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2921_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2921_left := by decide +kernel

private def box27686_31_gram2921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2921_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2921_right : Option (Grid 12) := box27686_31_gram2921_rightRows.map Grid.ofRows
private theorem box27686_31_gram2921_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2921_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2921_right := by decide +kernel

private def box27686_31_gram2922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2921_left.bind (run row27686Orientation.signs 13 0xb79421739731321021739143321043a787a32173a072a3717031))).map Grid.toRows)
private def box27686_31_gram2922_run0 : Option (Grid 12) := box27686_31_gram2922_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2922_run0_eq : (box27686_31_gram2921_left.bind (run row27686Orientation.signs 13 0xb79421739731321021739143321043a787a32173a072a3717031)) = box27686_31_gram2922_run0 := by decide +kernel

private theorem box27686_31_gram2922_run : box27686_31_gram2921_left.bind (run row27686Orientation.signs 13 0xb79421739731321021739143321043a787a32173a072a3717031) = box27686_31_gram2922_run0 :=
  box27686_31_gram2922_run0_eq

private def box27686_31_gram2922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2922_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2922_left : Option (Grid 12) := box27686_31_gram2922_leftRows.map Grid.ofRows
private theorem box27686_31_gram2922_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2922_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2922_left := by decide +kernel

private def box27686_31_gram2922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2922_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2922_right : Option (Grid 12) := box27686_31_gram2922_rightRows.map Grid.ofRows
private theorem box27686_31_gram2922_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2922_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2922_right := by decide +kernel

private def box27686_31_gram2923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2922_left.bind (run row27686Orientation.signs 32 0x21b6b17661a56175b265b593b193b283a6537632b781b371954163b891b8b586b376b176b193b781b3718621984063b8b376b176b193807387a184a1b781b3816371b176b785b1756175b1658573817387a1b78185417621b586847185418621321084a7b17561758573827352738173217387a1b7815371403176213210617587a38173217387a175a154a182a1a471a37176213210))).map Grid.toRows)
private def box27686_31_gram2923_run0 : Option (Grid 12) := box27686_31_gram2923_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2923_run0_eq : (box27686_31_gram2922_left.bind (run row27686Orientation.signs 32 0x21b6b17661a56175b265b593b193b283a6537632b781b371954163b891b8b586b376b176b193b781b3718621984063b8b376b176b193807387a184a1b781b3816371b176b785b1756175b1658573817387a1b78185417621b586847185418621321084a7b17561758573827352738173217387a1b7815371403176213210617587a38173217387a175a154a182a1a471a37176213210)) = box27686_31_gram2923_run0 := by decide +kernel

private def box27686_31_gram2923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2923_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a56175b265b593b193b283a6537632b781b371954163b891b8b586b376b176b193b781b3718621984063b8b376b176b193807387a184a1b781b3816371b176b785b1756175b1658573817387a1b7818541))).map Grid.toRows)
private def box27686_31_gram2923_run32 : Option (Grid 12) := box27686_31_gram2923_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2923_run32_eq : (box27686_31_gram2923_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a56175b265b593b193b283a6537632b781b371954163b891b8b586b376b176b193b781b3718621984063b8b376b176b193807387a184a1b781b3816371b176b785b1756175b1658573817387a1b7818541)) = box27686_31_gram2923_run32 := by decide +kernel

private def box27686_31_gram2923_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2923_run32.bind (run row27686Orientation.signs 11 0x21b6b17661a56175b265b593b193b283a6537632b781))).map Grid.toRows)
private def box27686_31_gram2923_run64 : Option (Grid 12) := box27686_31_gram2923_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2923_run64_eq : (box27686_31_gram2923_run32.bind (run row27686Orientation.signs 11 0x21b6b17661a56175b265b593b193b283a6537632b781)) = box27686_31_gram2923_run64 := by decide +kernel

private theorem box27686_31_gram2923_run : box27686_31_gram2922_left.bind (run row27686Orientation.signs 75 0x21b6b17661a56175b265b593b193b283a6537632b781b371954163b891b8b586b376b176b193b781b3718621984063b8b376b176b193807387a184a1b781b3816371b176b785b1756175b1658573817387a1b78185417621b586847185418621321084a7b17561758573827352738173217387a1b7815371403176213210617587a38173217387a175a154a182a1a471a37176213210) = box27686_31_gram2923_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x21b6b17661a56175b265b593b193b283a6537632b781b371954163b891b8b586b376b176b193b781b3718621984063b8b376b176b193807387a184a1b781b3816371b176b785b1756175b1658573817387a1b78185417621b586847185418621321084a7b17561758573827352738173217387a1b7815371403176213210617587a38173217387a175a154a182a1a471a37176213210 box27686_31_gram2923_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x21b6b17661a56175b265b593b193b283a6537632b781b371954163b891b8b586b376b176b193b781b3718621984063b8b376b176b193807387a184a1b781b3816371b176b785b1756175b1658573817387a1b7818541 box27686_31_gram2923_run32_eq (box27686_31_gram2923_run64_eq))

def box27686_31_gram2923 : Tree 12 := .close 75 0x21b6b17661a56175b265b593b193b283a6537632b781b371954163b891b8b586b376b176b193b781b3718621984063b8b376b176b193807387a184a1b781b3816371b176b785b1756175b1658573817387a1b78185417621b586847185418621321084a7b17561758573827352738173217387a1b7815371403176213210617587a38173217387a175a154a182a1a471a37176213210
private theorem box27686_31_gram2923_checked : box27686_31_gram2923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2922_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2923_run (by decide +kernel)

private def box27686_31_gram2924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2922_right.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696b898b696b898b6967586217621984096b898b69675617582a3a273217384a18621762132a09840a27381732173807387a1975384a19541973132a0964084a7617582a3a273827381739143605287a164a16471537153414031a621762132a043a7617587a3a273527381732173a073507387a175a154a182a1a471a37176213210))).map Grid.toRows)
private def box27686_31_gram2924_run0 : Option (Grid 12) := box27686_31_gram2924_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2924_run0_eq : (box27686_31_gram2922_right.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696b898b696b898b6967586217621984096b898b69675617582a3a273217384a18621762132a09840a27381732173807387a1975384a19541973132a0964084a7617582a3a273827381739143605287a164a16471537153414031a621762132a043a7617587a3a273527381732173a073507387a175a154a182a1a471a37176213210)) = box27686_31_gram2924_run0 := by decide +kernel

private def box27686_31_gram2924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2924_run0.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696b898b696b898b6967586217621984096b898b69675617582a3a273217384a18621762132a09840a27381732173807387a1975384a19541973132a0964084a76175))).map Grid.toRows)
private def box27686_31_gram2924_run32 : Option (Grid 12) := box27686_31_gram2924_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2924_run32_eq : (box27686_31_gram2924_run0.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696b898b696b898b6967586217621984096b898b69675617582a3a273217384a18621762132a09840a27381732173807387a1975384a19541973132a0964084a76175)) = box27686_31_gram2924_run32 := by decide +kernel

private def box27686_31_gram2924_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2924_run32.bind (run row27686Orientation.signs 7 0x96b898b696b898b696b898b696b8))).map Grid.toRows)
private def box27686_31_gram2924_run64 : Option (Grid 12) := box27686_31_gram2924_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2924_run64_eq : (box27686_31_gram2924_run32.bind (run row27686Orientation.signs 7 0x96b898b696b898b696b898b696b8)) = box27686_31_gram2924_run64 := by decide +kernel

private theorem box27686_31_gram2924_run : box27686_31_gram2922_right.bind (run row27686Orientation.signs 71 0x96b898b696b898b696b898b696b898b696b898b6967586217621984096b898b69675617582a3a273217384a18621762132a09840a27381732173807387a1975384a19541973132a0964084a7617582a3a273827381739143605287a164a16471537153414031a621762132a043a7617587a3a273527381732173a073507387a175a154a182a1a471a37176213210) = box27686_31_gram2924_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x96b898b696b898b696b898b696b898b696b898b6967586217621984096b898b69675617582a3a273217384a18621762132a09840a27381732173807387a1975384a19541973132a0964084a7617582a3a273827381739143605287a164a16471537153414031a621762132a043a7617587a3a273527381732173a073507387a175a154a182a1a471a37176213210 box27686_31_gram2924_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x96b898b696b898b696b898b696b898b696b898b6967586217621984096b898b69675617582a3a273217384a18621762132a09840a27381732173807387a1975384a19541973132a0964084a76175 box27686_31_gram2924_run32_eq (box27686_31_gram2924_run64_eq))

private def box27686_31_gram2924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2924_run64 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2924_left : Option (Grid 12) := box27686_31_gram2924_leftRows.map Grid.ofRows
private theorem box27686_31_gram2924_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2924_run64 0 0 1 7 (-35863253350089) false = box27686_31_gram2924_left := by decide +kernel

private def box27686_31_gram2924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2924_run64 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2924_right : Option (Grid 12) := box27686_31_gram2924_rightRows.map Grid.ofRows
private theorem box27686_31_gram2924_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2924_run64 0 0 1 7 (-35863253350089) true = box27686_31_gram2924_right := by decide +kernel

private def box27686_31_gram2925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2924_left.bind (run row27686Orientation.signs 32 0x865363826372856276818571537182618621762132a086b996b898b69675617587a382a3a273527381732173a07397539543a07275a15471a37153714371973170317621))).map Grid.toRows)
private def box27686_31_gram2925_run0 : Option (Grid 12) := box27686_31_gram2925_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2925_run0_eq : (box27686_31_gram2924_left.bind (run row27686Orientation.signs 32 0x865363826372856276818571537182618621762132a086b996b898b69675617587a382a3a273527381732173a07397539543a07275a15471a37153714371973170317621)) = box27686_31_gram2925_run0 := by decide +kernel

private def box27686_31_gram2925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2925_run0.bind (run row27686Orientation.signs 2 0x86536382))).map Grid.toRows)
private def box27686_31_gram2925_run32 : Option (Grid 12) := box27686_31_gram2925_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2925_run32_eq : (box27686_31_gram2925_run0.bind (run row27686Orientation.signs 2 0x86536382)) = box27686_31_gram2925_run32 := by decide +kernel

private theorem box27686_31_gram2925_run : box27686_31_gram2924_left.bind (run row27686Orientation.signs 34 0x865363826372856276818571537182618621762132a086b996b898b69675617587a382a3a273527381732173a07397539543a07275a15471a37153714371973170317621) = box27686_31_gram2925_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x865363826372856276818571537182618621762132a086b996b898b69675617587a382a3a273527381732173a07397539543a07275a15471a37153714371973170317621 box27686_31_gram2925_run0_eq (box27686_31_gram2925_run32_eq)

def box27686_31_gram2925 : Tree 12 := .close 34 0x865363826372856276818571537182618621762132a086b996b898b69675617587a382a3a273527381732173a07397539543a07275a15471a37153714371973170317621
private theorem box27686_31_gram2925_checked : box27686_31_gram2925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2924_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2925_run (by decide +kernel)

private def box27686_31_gram2926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2924_right.bind (run row27686Orientation.signs 20 0x816286b996b898b696756175957482a3a273817321739753954375a186715471a371537143717621))).map Grid.toRows)
private def box27686_31_gram2926_run0 : Option (Grid 12) := box27686_31_gram2926_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2926_run0_eq : (box27686_31_gram2924_right.bind (run row27686Orientation.signs 20 0x816286b996b898b696756175957482a3a273817321739753954375a186715471a371537143717621)) = box27686_31_gram2926_run0 := by decide +kernel

private theorem box27686_31_gram2926_run : box27686_31_gram2924_right.bind (run row27686Orientation.signs 20 0x816286b996b898b696756175957482a3a273817321739753954375a186715471a371537143717621) = box27686_31_gram2926_run0 :=
  box27686_31_gram2926_run0_eq

def box27686_31_gram2926 : Tree 12 := .close 20 0x816286b996b898b696756175957482a3a273817321739753954375a186715471a371537143717621
private theorem box27686_31_gram2926_checked : box27686_31_gram2926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2924_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2926_run (by decide +kernel)

def box27686_31_gram2924 : Tree 12 := .split 71 0x96b898b696b898b696b898b696b898b696b898b6967586217621984096b898b69675617582a3a273217384a18621762132a09840a27381732173807387a1975384a19541973132a0964084a7617582a3a273827381739143605287a164a16471537153414031a621762132a043a7617587a3a273527381732173a073507387a175a154a182a1a471a37176213210 1 7 (-35863253350089) box27686_31_gram2925 box27686_31_gram2926
private theorem box27686_31_gram2924_checked : box27686_31_gram2924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2922_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2924_run box27686_31_gram2924_left_eq box27686_31_gram2924_right_eq box27686_31_gram2925_checked box27686_31_gram2926_checked

def box27686_31_gram2922 : Tree 12 := .split 13 0xb79421739731321021739143321043a787a32173a072a3717031 1 10 (125664754436259) box27686_31_gram2923 box27686_31_gram2924
private theorem box27686_31_gram2922_checked : box27686_31_gram2922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2921_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2922_run box27686_31_gram2922_left_eq box27686_31_gram2922_right_eq box27686_31_gram2923_checked box27686_31_gram2924_checked

private def box27686_31_gram2927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2921_right.bind (run row27686Orientation.signs 26 0x762132a06175a2732173762132a06175a273762132a0a2738173217387a132a0a2738173321087a32173a073a072a37143717031))).map Grid.toRows)
private def box27686_31_gram2927_run0 : Option (Grid 12) := box27686_31_gram2927_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2927_run0_eq : (box27686_31_gram2921_right.bind (run row27686Orientation.signs 26 0x762132a06175a2732173762132a06175a273762132a0a2738173217387a132a0a2738173321087a32173a073a072a37143717031)) = box27686_31_gram2927_run0 := by decide +kernel

private theorem box27686_31_gram2927_run : box27686_31_gram2921_right.bind (run row27686Orientation.signs 26 0x762132a06175a2732173762132a06175a273762132a0a2738173217387a132a0a2738173321087a32173a073a072a37143717031) = box27686_31_gram2927_run0 :=
  box27686_31_gram2927_run0_eq

private def box27686_31_gram2927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2927_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2927_left : Option (Grid 12) := box27686_31_gram2927_leftRows.map Grid.ofRows
private theorem box27686_31_gram2927_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2927_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2927_left := by decide +kernel

private def box27686_31_gram2927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2927_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2927_right : Option (Grid 12) := box27686_31_gram2927_rightRows.map Grid.ofRows
private theorem box27686_31_gram2927_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2927_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2927_right := by decide +kernel

private def box27686_31_gram2928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2927_left.bind (run row27686Orientation.signs 32 0x52b6b593b2838273b371954191b8b1766175b19352738173b781b38176219840b176b1932173807387a184a1b781b381b176b785b1756175b165b586b79497318621762132a08573a2738273817321739143b78153718541403132a084a743a7b175617587a3a273a07387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2928_run0 : Option (Grid 12) := box27686_31_gram2928_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2928_run0_eq : (box27686_31_gram2927_left.bind (run row27686Orientation.signs 32 0x52b6b593b2838273b371954191b8b1766175b19352738173b781b38176219840b176b1932173807387a184a1b781b381b176b785b1756175b165b586b79497318621762132a08573a2738273817321739143b78153718541403132a084a743a7b175617587a3a273a07387a175a154a182a1a471a371)) = box27686_31_gram2928_run0 := by decide +kernel

private def box27686_31_gram2928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2928_run0.bind (run row27686Orientation.signs 27 0x52b6b593b2838273b371954191b8b1766175b19352738173b781b38176219840b176b1932173807387a184a1b781b381b176b785b175))).map Grid.toRows)
private def box27686_31_gram2928_run32 : Option (Grid 12) := box27686_31_gram2928_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2928_run32_eq : (box27686_31_gram2928_run0.bind (run row27686Orientation.signs 27 0x52b6b593b2838273b371954191b8b1766175b19352738173b781b38176219840b176b1932173807387a184a1b781b381b176b785b175)) = box27686_31_gram2928_run32 := by decide +kernel

private theorem box27686_31_gram2928_run : box27686_31_gram2927_left.bind (run row27686Orientation.signs 59 0x52b6b593b2838273b371954191b8b1766175b19352738173b781b38176219840b176b1932173807387a184a1b781b381b176b785b1756175b165b586b79497318621762132a08573a2738273817321739143b78153718541403132a084a743a7b175617587a3a273a07387a175a154a182a1a471a371) = box27686_31_gram2928_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x52b6b593b2838273b371954191b8b1766175b19352738173b781b38176219840b176b1932173807387a184a1b781b381b176b785b1756175b165b586b79497318621762132a08573a2738273817321739143b78153718541403132a084a743a7b175617587a3a273a07387a175a154a182a1a471a371 box27686_31_gram2928_run0_eq (box27686_31_gram2928_run32_eq)

def box27686_31_gram2928 : Tree 12 := .close 59 0x52b6b593b2838273b371954191b8b1766175b19352738173b781b38176219840b176b1932173807387a184a1b781b381b176b785b1756175b165b586b79497318621762132a08573a2738273817321739143b78153718541403132a084a743a7b175617587a3a273a07387a175a154a182a1a471a371
private theorem box27686_31_gram2928_checked : box27686_31_gram2928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2927_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2928_run (by decide +kernel)

private def box27686_31_gram2929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2927_right.bind (run row27686Orientation.signs 32 0xa9749764765497a36493a9637563a6536453a382a63276326371826186b963b996b8b39898b6967586217621984086b996b898b69576967561758273217384a18621762132a0984086b996b898b696756175a273827381732173807387a184a164718621762132a0984096b898b696756175a2738273817321738073975387a184a1954197318621762132a0a940984084a7a2738273817321738073914387a153715341403132a043a7617587a3a2738173a07387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2929_run0 : Option (Grid 12) := box27686_31_gram2929_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2929_run0_eq : (box27686_31_gram2927_right.bind (run row27686Orientation.signs 32 0xa9749764765497a36493a9637563a6536453a382a63276326371826186b963b996b8b39898b6967586217621984086b996b898b69576967561758273217384a18621762132a0984086b996b898b696756175a273827381732173807387a184a164718621762132a0984096b898b696756175a2738273817321738073975387a184a1954197318621762132a0a940984084a7a2738273817321738073914387a153715341403132a043a7617587a3a2738173a07387a175a154a182a1a471a371)) = box27686_31_gram2929_run0 := by decide +kernel

private def box27686_31_gram2929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2929_run0.bind (run row27686Orientation.signs 32 0xa9749764765497a36493a9637563a6536453a382a63276326371826186b963b996b8b39898b6967586217621984086b996b898b69576967561758273217384a18621762132a0984086b996b898b696756175a273827381732173807387a184a164718621762132a0984096b898b696756175a2738273817321738073975387a1))).map Grid.toRows)
private def box27686_31_gram2929_run32 : Option (Grid 12) := box27686_31_gram2929_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2929_run32_eq : (box27686_31_gram2929_run0.bind (run row27686Orientation.signs 32 0xa9749764765497a36493a9637563a6536453a382a63276326371826186b963b996b8b39898b6967586217621984086b996b898b69576967561758273217384a18621762132a0984086b996b898b696756175a273827381732173807387a184a164718621762132a0984096b898b696756175a2738273817321738073975387a1)) = box27686_31_gram2929_run32 := by decide +kernel

private def box27686_31_gram2929_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2929_run32.bind (run row27686Orientation.signs 32 0xa9749764765497a36493a9637563a6536453a382a63276326371826186b963b996b8b39898b6967586217621984086b996b898b69576967561758273217384a1))).map Grid.toRows)
private def box27686_31_gram2929_run64 : Option (Grid 12) := box27686_31_gram2929_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2929_run64_eq : (box27686_31_gram2929_run32.bind (run row27686Orientation.signs 32 0xa9749764765497a36493a9637563a6536453a382a63276326371826186b963b996b8b39898b6967586217621984086b996b898b69576967561758273217384a1)) = box27686_31_gram2929_run64 := by decide +kernel

private theorem box27686_31_gram2929_run : box27686_31_gram2927_right.bind (run row27686Orientation.signs 96 0xa9749764765497a36493a9637563a6536453a382a63276326371826186b963b996b8b39898b6967586217621984086b996b898b69576967561758273217384a18621762132a0984086b996b898b696756175a273827381732173807387a184a164718621762132a0984096b898b696756175a2738273817321738073975387a184a1954197318621762132a0a940984084a7a2738273817321738073914387a153715341403132a043a7617587a3a2738173a07387a175a154a182a1a471a371) = box27686_31_gram2929_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0xa9749764765497a36493a9637563a6536453a382a63276326371826186b963b996b8b39898b6967586217621984086b996b898b69576967561758273217384a18621762132a0984086b996b898b696756175a273827381732173807387a184a164718621762132a0984096b898b696756175a2738273817321738073975387a184a1954197318621762132a0a940984084a7a2738273817321738073914387a153715341403132a043a7617587a3a2738173a07387a175a154a182a1a471a371 box27686_31_gram2929_run0_eq (run_from_eq row27686Orientation.signs 32 32 0xa9749764765497a36493a9637563a6536453a382a63276326371826186b963b996b8b39898b6967586217621984086b996b898b69576967561758273217384a18621762132a0984086b996b898b696756175a273827381732173807387a184a164718621762132a0984096b898b696756175a2738273817321738073975387a1 box27686_31_gram2929_run32_eq (box27686_31_gram2929_run64_eq))

def box27686_31_gram2929 : Tree 12 := .close 96 0xa9749764765497a36493a9637563a6536453a382a63276326371826186b963b996b8b39898b6967586217621984086b996b898b69576967561758273217384a18621762132a0984086b996b898b696756175a273827381732173807387a184a164718621762132a0984096b898b696756175a2738273817321738073975387a184a1954197318621762132a0a940984084a7a2738273817321738073914387a153715341403132a043a7617587a3a2738173a07387a175a154a182a1a471a371
private theorem box27686_31_gram2929_checked : box27686_31_gram2929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2927_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2929_run (by decide +kernel)

def box27686_31_gram2927 : Tree 12 := .split 26 0x762132a06175a2732173762132a06175a273762132a0a2738173217387a132a0a2738173321087a32173a073a072a37143717031 1 10 (125664754436259) box27686_31_gram2928 box27686_31_gram2929
private theorem box27686_31_gram2927_checked : box27686_31_gram2927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2921_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2927_run box27686_31_gram2927_left_eq box27686_31_gram2927_right_eq box27686_31_gram2928_checked box27686_31_gram2929_checked

def box27686_31_gram2921 : Tree 12 := .split 16 0x61a5a65376536352527353713270632032102173607275a1a471547143717031 3 7 (63243988010995) box27686_31_gram2922 box27686_31_gram2927
private theorem box27686_31_gram2921_checked : box27686_31_gram2921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2913_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2921_run box27686_31_gram2921_left_eq box27686_31_gram2921_right_eq box27686_31_gram2922_checked box27686_31_gram2927_checked

def box27686_31_gram2913 : Tree 12 := .split 0 0x0 1 7 (-41300402572187) box27686_31_gram2914 box27686_31_gram2921
theorem box27686_31_gram2913_checked : box27686_31_gram2913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2912_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2913_run box27686_31_gram2913_left_eq box27686_31_gram2913_right_eq box27686_31_gram2914_checked box27686_31_gram2921_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
