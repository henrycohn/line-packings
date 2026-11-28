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
private theorem box27686_31_gram3166_run : box27686_31_gram3165_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3165_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3165_left

private def box27686_31_gram3166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3165_left 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram3166_left : Option (Grid 12) := box27686_31_gram3166_leftRows.map Grid.ofRows
private theorem box27686_31_gram3166_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3165_left 0 0 1 7 (-41300402572187) false = box27686_31_gram3166_left := by decide +kernel

private def box27686_31_gram3166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3165_left 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram3166_right : Option (Grid 12) := box27686_31_gram3166_rightRows.map Grid.ofRows
private theorem box27686_31_gram3166_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3165_left 0 0 1 7 (-41300402572187) true = box27686_31_gram3166_right := by decide +kernel

private def box27686_31_gram3167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3166_left.bind (run row27686Orientation.signs 9 0x765363725471327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram3167_run0 : Option (Grid 12) := box27686_31_gram3167_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3167_run0_eq : (box27686_31_gram3166_left.bind (run row27686Orientation.signs 9 0x765363725471327043a775a1a471a3717031)) = box27686_31_gram3167_run0 := by decide +kernel

private theorem box27686_31_gram3167_run : box27686_31_gram3166_left.bind (run row27686Orientation.signs 9 0x765363725471327043a775a1a471a3717031) = box27686_31_gram3167_run0 :=
  box27686_31_gram3167_run0_eq

private def box27686_31_gram3167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3167_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3167_left : Option (Grid 12) := box27686_31_gram3167_leftRows.map Grid.ofRows
private theorem box27686_31_gram3167_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3167_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3167_left := by decide +kernel

private def box27686_31_gram3167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3167_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3167_right : Option (Grid 12) := box27686_31_gram3167_rightRows.map Grid.ofRows
private theorem box27686_31_gram3167_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3167_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3167_right := by decide +kernel

private def box27686_31_gram3168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3167_left.bind (run row27686Orientation.signs 32 0x61757621617576218193984061a595419731a62184a061a5a273827321738073a65376539143635287a14031327084a743a787a35273a0736372a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram3168_run0 : Option (Grid 12) := box27686_31_gram3168_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3168_run0_eq : (box27686_31_gram3167_left.bind (run row27686Orientation.signs 32 0x61757621617576218193984061a595419731a62184a061a5a273827321738073a65376539143635287a14031327084a743a787a35273a0736372a072a371537143717031)) = box27686_31_gram3168_run0 := by decide +kernel

private def box27686_31_gram3168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3168_run0.bind (run row27686Orientation.signs 2 0x61757621))).map Grid.toRows)
private def box27686_31_gram3168_run32 : Option (Grid 12) := box27686_31_gram3168_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3168_run32_eq : (box27686_31_gram3168_run0.bind (run row27686Orientation.signs 2 0x61757621)) = box27686_31_gram3168_run32 := by decide +kernel

private theorem box27686_31_gram3168_run : box27686_31_gram3167_left.bind (run row27686Orientation.signs 34 0x61757621617576218193984061a595419731a62184a061a5a273827321738073a65376539143635287a14031327084a743a787a35273a0736372a072a371537143717031) = box27686_31_gram3168_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61757621617576218193984061a595419731a62184a061a5a273827321738073a65376539143635287a14031327084a743a787a35273a0736372a072a371537143717031 box27686_31_gram3168_run0_eq (box27686_31_gram3168_run32_eq)

private def box27686_31_gram3168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3168_run32 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3168_left : Option (Grid 12) := box27686_31_gram3168_leftRows.map Grid.ofRows
private theorem box27686_31_gram3168_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3168_run32 0 0 1 10 (125664754436259) false = box27686_31_gram3168_left := by decide +kernel

private def box27686_31_gram3168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3168_run32 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3168_right : Option (Grid 12) := box27686_31_gram3168_rightRows.map Grid.ofRows
private theorem box27686_31_gram3168_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3168_run32 0 0 1 10 (125664754436259) true = box27686_31_gram3168_right := by decide +kernel

private def box27686_31_gram3169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3168_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371973186217621984086b996b898b66175819382738073975391439043967153719541403186217621984084a743a7617587a382a3a2738073975387a175a154a182a1a471a3717621))).map Grid.toRows)
private def box27686_31_gram3169_run0 : Option (Grid 12) := box27686_31_gram3169_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3169_run0_eq : (box27686_31_gram3168_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371973186217621984086b996b898b66175819382738073975391439043967153719541403186217621984084a743a7617587a382a3a2738073975387a175a154a182a1a471a3717621)) = box27686_31_gram3169_run0 := by decide +kernel

private def box27686_31_gram3169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3169_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967163719731862176219840))).map Grid.toRows)
private def box27686_31_gram3169_run32 : Option (Grid 12) := box27686_31_gram3169_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3169_run32_eq : (box27686_31_gram3169_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967163719731862176219840)) = box27686_31_gram3169_run32 := by decide +kernel

private theorem box27686_31_gram3169_run : box27686_31_gram3168_left.bind (run row27686Orientation.signs 42 0x63b996b8b39898b696716371973186217621984086b996b898b66175819382738073975391439043967153719541403186217621984084a743a7617587a382a3a2738073975387a175a154a182a1a471a3717621) = box27686_31_gram3169_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b696716371973186217621984086b996b898b66175819382738073975391439043967153719541403186217621984084a743a7617587a382a3a2738073975387a175a154a182a1a471a3717621 box27686_31_gram3169_run0_eq (box27686_31_gram3169_run32_eq)

def box27686_31_gram3169 : Tree 12 := .close 42 0x63b996b8b39898b696716371973186217621984086b996b898b66175819382738073975391439043967153719541403186217621984084a743a7617587a382a3a2738073975387a175a154a182a1a471a3717621
private theorem box27686_31_gram3169_checked : box27686_31_gram3169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3168_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3169_run (by decide +kernel)

private def box27686_31_gram3170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3168_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617581939671973186217621984086b996b884a798b661758273817380739753914387a196715371403186217621984084a743a7617587a382a3a27381738073975387a175a182a1a471a3717621))).map Grid.toRows)
private def box27686_31_gram3170_run0 : Option (Grid 12) := box27686_31_gram3170_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3170_run0_eq : (box27686_31_gram3168_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617581939671973186217621984086b996b884a798b661758273817380739753914387a196715371403186217621984084a743a7617587a382a3a27381738073975387a175a182a1a471a3717621)) = box27686_31_gram3170_run0 := by decide +kernel

private def box27686_31_gram3170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3170_run0.bind (run row27686Orientation.signs 11 0x826186b996b898b66175819396719731862176219840))).map Grid.toRows)
private def box27686_31_gram3170_run32 : Option (Grid 12) := box27686_31_gram3170_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3170_run32_eq : (box27686_31_gram3170_run0.bind (run row27686Orientation.signs 11 0x826186b996b898b66175819396719731862176219840)) = box27686_31_gram3170_run32 := by decide +kernel

private theorem box27686_31_gram3170_run : box27686_31_gram3168_right.bind (run row27686Orientation.signs 43 0x826186b996b898b6617581939671973186217621984086b996b884a798b661758273817380739753914387a196715371403186217621984084a743a7617587a382a3a27381738073975387a175a182a1a471a3717621) = box27686_31_gram3170_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826186b996b898b6617581939671973186217621984086b996b884a798b661758273817380739753914387a196715371403186217621984084a743a7617587a382a3a27381738073975387a175a182a1a471a3717621 box27686_31_gram3170_run0_eq (box27686_31_gram3170_run32_eq)

def box27686_31_gram3170 : Tree 12 := .close 43 0x826186b996b898b6617581939671973186217621984086b996b884a798b661758273817380739753914387a196715371403186217621984084a743a7617587a382a3a27381738073975387a175a182a1a471a3717621
private theorem box27686_31_gram3170_checked : box27686_31_gram3170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3168_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3170_run (by decide +kernel)

def box27686_31_gram3168 : Tree 12 := .split 34 0x61757621617576218193984061a595419731a62184a061a5a273827321738073a65376539143635287a14031327084a743a787a35273a0736372a072a371537143717031 1 10 (125664754436259) box27686_31_gram3169 box27686_31_gram3170
private theorem box27686_31_gram3168_checked : box27686_31_gram3168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3167_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3168_run box27686_31_gram3168_left_eq box27686_31_gram3168_right_eq box27686_31_gram3169_checked box27686_31_gram3170_checked

private def box27686_31_gram3171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3167_right.bind (run row27686Orientation.signs 9 0x63525273217332706372a072537143717031))).map Grid.toRows)
private def box27686_31_gram3171_run0 : Option (Grid 12) := box27686_31_gram3171_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3171_run0_eq : (box27686_31_gram3167_right.bind (run row27686Orientation.signs 9 0x63525273217332706372a072537143717031)) = box27686_31_gram3171_run0 := by decide +kernel

private theorem box27686_31_gram3171_run : box27686_31_gram3167_right.bind (run row27686Orientation.signs 9 0x63525273217332706372a072537143717031) = box27686_31_gram3171_run0 :=
  box27686_31_gram3171_run0_eq

private def box27686_31_gram3171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3171_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3171_left : Option (Grid 12) := box27686_31_gram3171_leftRows.map Grid.ofRows
private theorem box27686_31_gram3171_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3171_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3171_left := by decide +kernel

private def box27686_31_gram3171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3171_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3171_right : Option (Grid 12) := box27686_31_gram3171_rightRows.map Grid.ofRows
private theorem box27686_31_gram3171_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3171_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3171_right := by decide +kernel

private def box27686_31_gram3172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3171_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186217621984086b996b89675617597539671954197318621762184a09840617582738173a0738073914353714031762184a743a761a587a3a653765387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3172_run0 : Option (Grid 12) := box27686_31_gram3172_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3172_run0_eq : (box27686_31_gram3171_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186217621984086b996b89675617597539671954197318621762184a09840617582738173a0738073914353714031762184a743a761a587a3a653765387a175a154a182a1a471a371)) = box27686_31_gram3172_run0 := by decide +kernel

private def box27686_31_gram3172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3172_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b66175967186217621984086b9))).map Grid.toRows)
private def box27686_31_gram3172_run32 : Option (Grid 12) := box27686_31_gram3172_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3172_run32_eq : (box27686_31_gram3172_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b66175967186217621984086b9)) = box27686_31_gram3172_run32 := by decide +kernel

private theorem box27686_31_gram3172_run : box27686_31_gram3171_left.bind (run row27686Orientation.signs 42 0x826186b996b898b66175967186217621984086b996b89675617597539671954197318621762184a09840617582738173a0738073914353714031762184a743a761a587a3a653765387a175a154a182a1a471a371) = box27686_31_gram3172_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b898b66175967186217621984086b996b89675617597539671954197318621762184a09840617582738173a0738073914353714031762184a743a761a587a3a653765387a175a154a182a1a471a371 box27686_31_gram3172_run0_eq (box27686_31_gram3172_run32_eq)

def box27686_31_gram3172 : Tree 12 := .close 42 0x826186b996b898b66175967186217621984086b996b89675617597539671954197318621762184a09840617582738173a0738073914353714031762184a743a761a587a3a653765387a175a154a182a1a471a371
private theorem box27686_31_gram3172_checked : box27686_31_gram3172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3171_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3172_run (by decide +kernel)

private def box27686_31_gram3173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3171_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186217621984086b996b882a721a76175a27382738173217387a196718621762184a032709840617580739753a0517051954197315031762184a084a761a582738173a07380735073a65376539143635287a182a15371403143a721a787a3a273527375a1a471a371))).map Grid.toRows)
private def box27686_31_gram3173_run0 : Option (Grid 12) := box27686_31_gram3173_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3173_run0_eq : (box27686_31_gram3171_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186217621984086b996b882a721a76175a27382738173217387a196718621762184a032709840617580739753a0517051954197315031762184a084a761a582738173a07380735073a65376539143635287a182a15371403143a721a787a3a273527375a1a471a371)) = box27686_31_gram3173_run0 := by decide +kernel

private def box27686_31_gram3173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3173_run0.bind (run row27686Orientation.signs 28 0x70627681608186b996b898b66175967186217621984086b996b882a721a76175a27382738173217387a196718621762184a0327098406175))).map Grid.toRows)
private def box27686_31_gram3173_run32 : Option (Grid 12) := box27686_31_gram3173_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3173_run32_eq : (box27686_31_gram3173_run0.bind (run row27686Orientation.signs 28 0x70627681608186b996b898b66175967186217621984086b996b882a721a76175a27382738173217387a196718621762184a0327098406175)) = box27686_31_gram3173_run32 := by decide +kernel

private theorem box27686_31_gram3173_run : box27686_31_gram3171_right.bind (run row27686Orientation.signs 60 0x70627681608186b996b898b66175967186217621984086b996b882a721a76175a27382738173217387a196718621762184a032709840617580739753a0517051954197315031762184a084a761a582738173a07380735073a65376539143635287a182a15371403143a721a787a3a273527375a1a471a371) = box27686_31_gram3173_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x70627681608186b996b898b66175967186217621984086b996b882a721a76175a27382738173217387a196718621762184a032709840617580739753a0517051954197315031762184a084a761a582738173a07380735073a65376539143635287a182a15371403143a721a787a3a273527375a1a471a371 box27686_31_gram3173_run0_eq (box27686_31_gram3173_run32_eq)

def box27686_31_gram3173 : Tree 12 := .close 60 0x70627681608186b996b898b66175967186217621984086b996b882a721a76175a27382738173217387a196718621762184a032709840617580739753a0517051954197315031762184a084a761a582738173a07380735073a65376539143635287a182a15371403143a721a787a3a273527375a1a471a371
private theorem box27686_31_gram3173_checked : box27686_31_gram3173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3171_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3173_run (by decide +kernel)

def box27686_31_gram3171 : Tree 12 := .split 9 0x63525273217332706372a072537143717031 1 10 (125664754436259) box27686_31_gram3172 box27686_31_gram3173
private theorem box27686_31_gram3171_checked : box27686_31_gram3171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3167_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3171_run box27686_31_gram3171_left_eq box27686_31_gram3171_right_eq box27686_31_gram3172_checked box27686_31_gram3173_checked

def box27686_31_gram3167 : Tree 12 := .split 9 0x765363725471327043a775a1a471a3717031 3 7 (74960377582070) box27686_31_gram3168 box27686_31_gram3171
private theorem box27686_31_gram3167_checked : box27686_31_gram3167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3166_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3167_run box27686_31_gram3167_left_eq box27686_31_gram3167_right_eq box27686_31_gram3168_checked box27686_31_gram3171_checked

private def box27686_31_gram3174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3166_right.bind (run row27686Orientation.signs 10 0x6352527363725371327075a15471437176517031))).map Grid.toRows)
private def box27686_31_gram3174_run0 : Option (Grid 12) := box27686_31_gram3174_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3174_run0_eq : (box27686_31_gram3166_right.bind (run row27686Orientation.signs 10 0x6352527363725371327075a15471437176517031)) = box27686_31_gram3174_run0 := by decide +kernel

private theorem box27686_31_gram3174_run : box27686_31_gram3166_right.bind (run row27686Orientation.signs 10 0x6352527363725371327075a15471437176517031) = box27686_31_gram3174_run0 :=
  box27686_31_gram3174_run0_eq

private def box27686_31_gram3174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3174_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3174_left : Option (Grid 12) := box27686_31_gram3174_leftRows.map Grid.ofRows
private theorem box27686_31_gram3174_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3174_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3174_left := by decide +kernel

private def box27686_31_gram3174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3174_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3174_right : Option (Grid 12) := box27686_31_gram3174_rightRows.map Grid.ofRows
private theorem box27686_31_gram3174_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3174_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3174_right := by decide +kernel

private def box27686_31_gram3175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3174_left.bind (run row27686Orientation.signs 23 0x762132a06175a2732173762132a06175a27376218173217332a061a587a3a273a073a6537653a072a37153717031))).map Grid.toRows)
private def box27686_31_gram3175_run0 : Option (Grid 12) := box27686_31_gram3175_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3175_run0_eq : (box27686_31_gram3174_left.bind (run row27686Orientation.signs 23 0x762132a06175a2732173762132a06175a27376218173217332a061a587a3a273a073a6537653a072a37153717031)) = box27686_31_gram3175_run0 := by decide +kernel

private theorem box27686_31_gram3175_run : box27686_31_gram3174_left.bind (run row27686Orientation.signs 23 0x762132a06175a2732173762132a06175a27376218173217332a061a587a3a273a073a6537653a072a37153717031) = box27686_31_gram3175_run0 :=
  box27686_31_gram3175_run0_eq

private def box27686_31_gram3175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3175_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3175_left : Option (Grid 12) := box27686_31_gram3175_leftRows.map Grid.ofRows
private theorem box27686_31_gram3175_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3175_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3175_left := by decide +kernel

private def box27686_31_gram3175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3175_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3175_right : Option (Grid 12) := box27686_31_gram3175_rightRows.map Grid.ofRows
private theorem box27686_31_gram3175_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3175_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3175_right := by decide +kernel

private def box27686_31_gram3176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3175_left.bind (run row27686Orientation.signs 32 0x1083817380a2a08281628732826186b996b898b696759753984086b996b898b69576967584a186217621984096b898b696756175827381732173807387a184a18621762132a0984096b86175a2738273817321738073975387a184a195418621762132a0984084a7a2738273817321738073914387a15371403132a043a7617587a3a2738173a07387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3176_run0 : Option (Grid 12) := box27686_31_gram3176_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3176_run0_eq : (box27686_31_gram3175_left.bind (run row27686Orientation.signs 32 0x1083817380a2a08281628732826186b996b898b696759753984086b996b898b69576967584a186217621984096b898b696756175827381732173807387a184a18621762132a0984096b86175a2738273817321738073975387a184a195418621762132a0984084a7a2738273817321738073914387a15371403132a043a7617587a3a2738173a07387a175a154a182a1a471a371)) = box27686_31_gram3176_run0 := by decide +kernel

private def box27686_31_gram3176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3176_run0.bind (run row27686Orientation.signs 32 0x1083817380a2a08281628732826186b996b898b696759753984086b996b898b69576967584a186217621984096b898b696756175827381732173807387a184a18621762132a0984096b86175a273827381732173))).map Grid.toRows)
private def box27686_31_gram3176_run32 : Option (Grid 12) := box27686_31_gram3176_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3176_run32_eq : (box27686_31_gram3176_run0.bind (run row27686Orientation.signs 32 0x1083817380a2a08281628732826186b996b898b696759753984086b996b898b69576967584a186217621984096b898b696756175827381732173807387a184a18621762132a0984096b86175a273827381732173)) = box27686_31_gram3176_run32 := by decide +kernel

private def box27686_31_gram3176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3176_run32.bind (run row27686Orientation.signs 10 0x1083817380a2a08281628732826186b996b898b6))).map Grid.toRows)
private def box27686_31_gram3176_run64 : Option (Grid 12) := box27686_31_gram3176_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3176_run64_eq : (box27686_31_gram3176_run32.bind (run row27686Orientation.signs 10 0x1083817380a2a08281628732826186b996b898b6)) = box27686_31_gram3176_run64 := by decide +kernel

private theorem box27686_31_gram3176_run : box27686_31_gram3175_left.bind (run row27686Orientation.signs 74 0x1083817380a2a08281628732826186b996b898b696759753984086b996b898b69576967584a186217621984096b898b696756175827381732173807387a184a18621762132a0984096b86175a2738273817321738073975387a184a195418621762132a0984084a7a2738273817321738073914387a15371403132a043a7617587a3a2738173a07387a175a154a182a1a471a371) = box27686_31_gram3176_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x1083817380a2a08281628732826186b996b898b696759753984086b996b898b69576967584a186217621984096b898b696756175827381732173807387a184a18621762132a0984096b86175a2738273817321738073975387a184a195418621762132a0984084a7a2738273817321738073914387a15371403132a043a7617587a3a2738173a07387a175a154a182a1a471a371 box27686_31_gram3176_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x1083817380a2a08281628732826186b996b898b696759753984086b996b898b69576967584a186217621984096b898b696756175827381732173807387a184a18621762132a0984096b86175a273827381732173 box27686_31_gram3176_run32_eq (box27686_31_gram3176_run64_eq))

def box27686_31_gram3176 : Tree 12 := .close 74 0x1083817380a2a08281628732826186b996b898b696759753984086b996b898b69576967584a186217621984096b898b696756175827381732173807387a184a18621762132a0984096b86175a2738273817321738073975387a184a195418621762132a0984084a7a2738273817321738073914387a15371403132a043a7617587a3a2738173a07387a175a154a182a1a471a371
private theorem box27686_31_gram3176_checked : box27686_31_gram3176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3175_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3176_run (by decide +kernel)

private def box27686_31_gram3177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3175_right.bind (run row27686Orientation.signs 32 0x76323261763163b996b8b39898b6967586b996b898b6957686b996b898b696756175637186217621984096b884a782a721a798b696756175a273827321738073975387a195418621762132a0984084a782a7a2738273817321738073914387a15371403132a043a7617587a3a2738173a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram3177_run0 : Option (Grid 12) := box27686_31_gram3177_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3177_run0_eq : (box27686_31_gram3175_right.bind (run row27686Orientation.signs 32 0x76323261763163b996b8b39898b6967586b996b898b6957686b996b898b696756175637186217621984096b884a782a721a798b696756175a273827321738073975387a195418621762132a0984084a782a7a2738273817321738073914387a15371403132a043a7617587a3a2738173a07387a175a154a1a471a371)) = box27686_31_gram3177_run0 := by decide +kernel

private def box27686_31_gram3177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3177_run0.bind (run row27686Orientation.signs 30 0x76323261763163b996b8b39898b6967586b996b898b6957686b996b898b696756175637186217621984096b884a782a721a798b696756175a2738273))).map Grid.toRows)
private def box27686_31_gram3177_run32 : Option (Grid 12) := box27686_31_gram3177_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3177_run32_eq : (box27686_31_gram3177_run0.bind (run row27686Orientation.signs 30 0x76323261763163b996b8b39898b6967586b996b898b6957686b996b898b696756175637186217621984096b884a782a721a798b696756175a2738273)) = box27686_31_gram3177_run32 := by decide +kernel

private theorem box27686_31_gram3177_run : box27686_31_gram3175_right.bind (run row27686Orientation.signs 62 0x76323261763163b996b8b39898b6967586b996b898b6957686b996b898b696756175637186217621984096b884a782a721a798b696756175a273827321738073975387a195418621762132a0984084a782a7a2738273817321738073914387a15371403132a043a7617587a3a2738173a07387a175a154a1a471a371) = box27686_31_gram3177_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x76323261763163b996b8b39898b6967586b996b898b6957686b996b898b696756175637186217621984096b884a782a721a798b696756175a273827321738073975387a195418621762132a0984084a782a7a2738273817321738073914387a15371403132a043a7617587a3a2738173a07387a175a154a1a471a371 box27686_31_gram3177_run0_eq (box27686_31_gram3177_run32_eq)

def box27686_31_gram3177 : Tree 12 := .close 62 0x76323261763163b996b8b39898b6967586b996b898b6957686b996b898b696756175637186217621984096b884a782a721a798b696756175a273827321738073975387a195418621762132a0984084a782a7a2738273817321738073914387a15371403132a043a7617587a3a2738173a07387a175a154a1a471a371
private theorem box27686_31_gram3177_checked : box27686_31_gram3177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3175_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3177_run (by decide +kernel)

def box27686_31_gram3175 : Tree 12 := .split 23 0x762132a06175a2732173762132a06175a27376218173217332a061a587a3a273a073a6537653a072a37153717031 1 10 (125664754436259) box27686_31_gram3176 box27686_31_gram3177
private theorem box27686_31_gram3175_checked : box27686_31_gram3175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3174_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3175_run box27686_31_gram3175_left_eq box27686_31_gram3175_right_eq box27686_31_gram3176_checked box27686_31_gram3177_checked

private def box27686_31_gram3178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3174_right.bind (run row27686Orientation.signs 25 0x81732173762132a06175a273217387a1762132a0a273217332a061a587a3a273a073a65376539143a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram3178_run0 : Option (Grid 12) := box27686_31_gram3178_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3178_run0_eq : (box27686_31_gram3174_right.bind (run row27686Orientation.signs 25 0x81732173762132a06175a273217387a1762132a0a273217332a061a587a3a273a073a65376539143a072a371537143717031)) = box27686_31_gram3178_run0 := by decide +kernel

private theorem box27686_31_gram3178_run : box27686_31_gram3174_right.bind (run row27686Orientation.signs 25 0x81732173762132a06175a273217387a1762132a0a273217332a061a587a3a273a073a65376539143a072a371537143717031) = box27686_31_gram3178_run0 :=
  box27686_31_gram3178_run0_eq

private def box27686_31_gram3178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3178_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3178_left : Option (Grid 12) := box27686_31_gram3178_leftRows.map Grid.ofRows
private theorem box27686_31_gram3178_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3178_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3178_left := by decide +kernel

private def box27686_31_gram3178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3178_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3178_right : Option (Grid 12) := box27686_31_gram3178_rightRows.map Grid.ofRows
private theorem box27686_31_gram3178_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3178_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3178_right := by decide +kernel

private def box27686_31_gram3179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3178_left.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b69675867163717621984086b996b898b696756175217384a18671762132a09840974096b898b696756175a273817321738073975387a184a18671405195415031762132a09840974084a76175a273817321738073914387a153714051762132a043a7617587a3a2738173a073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram3179_run0 : Option (Grid 12) := box27686_31_gram3179_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3179_run0_eq : (box27686_31_gram3178_left.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b69675867163717621984086b996b898b696756175217384a18671762132a09840974096b898b696756175a273817321738073975387a184a18671405195415031762132a09840974084a76175a273817321738073914387a153714051762132a043a7617587a3a2738173a073507387a175a154a150a1a471a371)) = box27686_31_gram3179_run0 := by decide +kernel

private def box27686_31_gram3179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3179_run0.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b69675867163717621984086b996b898b696756175217384a18671762132a09840974096b898b696756175a273817321738073975387a184a18671))).map Grid.toRows)
private def box27686_31_gram3179_run32 : Option (Grid 12) := box27686_31_gram3179_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3179_run32_eq : (box27686_31_gram3179_run0.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b69675867163717621984086b996b898b696756175217384a18671762132a09840974096b898b696756175a273817321738073975387a184a18671)) = box27686_31_gram3179_run32 := by decide +kernel

private def box27686_31_gram3179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3179_run32.bind (run row27686Orientation.signs 4 0x7632768186b963b9))).map Grid.toRows)
private def box27686_31_gram3179_run64 : Option (Grid 12) := box27686_31_gram3179_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3179_run64_eq : (box27686_31_gram3179_run32.bind (run row27686Orientation.signs 4 0x7632768186b963b9)) = box27686_31_gram3179_run64 := by decide +kernel

private theorem box27686_31_gram3179_run : box27686_31_gram3178_left.bind (run row27686Orientation.signs 68 0x7632768186b963b996b8b39898b69675867163717621984086b996b898b696756175217384a18671762132a09840974096b898b696756175a273817321738073975387a184a18671405195415031762132a09840974084a76175a273817321738073914387a153714051762132a043a7617587a3a2738173a073507387a175a154a150a1a471a371) = box27686_31_gram3179_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x7632768186b963b996b8b39898b69675867163717621984086b996b898b696756175217384a18671762132a09840974096b898b696756175a273817321738073975387a184a18671405195415031762132a09840974084a76175a273817321738073914387a153714051762132a043a7617587a3a2738173a073507387a175a154a150a1a471a371 box27686_31_gram3179_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x7632768186b963b996b8b39898b69675867163717621984086b996b898b696756175217384a18671762132a09840974096b898b696756175a273817321738073975387a184a18671 box27686_31_gram3179_run32_eq (box27686_31_gram3179_run64_eq))

def box27686_31_gram3179 : Tree 12 := .close 68 0x7632768186b963b996b8b39898b69675867163717621984086b996b898b696756175217384a18671762132a09840974096b898b696756175a273817321738073975387a184a18671405195415031762132a09840974084a76175a273817321738073914387a153714051762132a043a7617587a3a2738173a073507387a175a154a150a1a471a371
private theorem box27686_31_gram3179_checked : box27686_31_gram3179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3178_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3179_run (by decide +kernel)

private def box27686_31_gram3180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3178_right.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39843a798b6a3826052826186b996b898b6967564756175a6218621762198a032a0a940974096b882a721a798b696756175a27382732173807387a1a05170514051954150318621762198a032a0a940974082a721a76175a2738273527381732173807350739753914387a1537195414031762132a043a732a7617587a3a2738173a07387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram3180_run0 : Option (Grid 12) := box27686_31_gram3180_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3180_run0_eq : (box27686_31_gram3178_right.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39843a798b6a3826052826186b996b898b6967564756175a6218621762198a032a0a940974096b882a721a798b696756175a27382732173807387a1a05170514051954150318621762198a032a0a940974082a721a76175a2738273527381732173807350739753914387a1537195414031762132a043a732a7617587a3a2738173a07387a175a154a150a1a471a371)) = box27686_31_gram3180_run0 := by decide +kernel

private def box27686_31_gram3180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3180_run0.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39843a798b6a3826052826186b996b898b6967564756175a6218621762198a032a0a940974096b882a721a798b696756175a27382732173807387a1a05170514051954150318621762198a032a0a940))).map Grid.toRows)
private def box27686_31_gram3180_run32 : Option (Grid 12) := box27686_31_gram3180_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3180_run32_eq : (box27686_31_gram3180_run0.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39843a798b6a3826052826186b996b898b6967564756175a6218621762198a032a0a940974096b882a721a798b696756175a27382732173807387a1a05170514051954150318621762198a032a0a940)) = box27686_31_gram3180_run32 := by decide +kernel

private def box27686_31_gram3180_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3180_run32.bind (run row27686Orientation.signs 13 0x6431649063b960a996b8b39843a798b6a3826052826186b996b8))).map Grid.toRows)
private def box27686_31_gram3180_run64 : Option (Grid 12) := box27686_31_gram3180_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3180_run64_eq : (box27686_31_gram3180_run32.bind (run row27686Orientation.signs 13 0x6431649063b960a996b8b39843a798b6a3826052826186b996b8)) = box27686_31_gram3180_run64 := by decide +kernel

private theorem box27686_31_gram3180_run : box27686_31_gram3178_right.bind (run row27686Orientation.signs 77 0x6431649063b960a996b8b39843a798b6a3826052826186b996b898b6967564756175a6218621762198a032a0a940974096b882a721a798b696756175a27382732173807387a1a05170514051954150318621762198a032a0a940974082a721a76175a2738273527381732173807350739753914387a1537195414031762132a043a732a7617587a3a2738173a07387a175a154a150a1a471a371) = box27686_31_gram3180_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x6431649063b960a996b8b39843a798b6a3826052826186b996b898b6967564756175a6218621762198a032a0a940974096b882a721a798b696756175a27382732173807387a1a05170514051954150318621762198a032a0a940974082a721a76175a2738273527381732173807350739753914387a1537195414031762132a043a732a7617587a3a2738173a07387a175a154a150a1a471a371 box27686_31_gram3180_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x6431649063b960a996b8b39843a798b6a3826052826186b996b898b6967564756175a6218621762198a032a0a940974096b882a721a798b696756175a27382732173807387a1a05170514051954150318621762198a032a0a940 box27686_31_gram3180_run32_eq (box27686_31_gram3180_run64_eq))

def box27686_31_gram3180 : Tree 12 := .close 77 0x6431649063b960a996b8b39843a798b6a3826052826186b996b898b6967564756175a6218621762198a032a0a940974096b882a721a798b696756175a27382732173807387a1a05170514051954150318621762198a032a0a940974082a721a76175a2738273527381732173807350739753914387a1537195414031762132a043a732a7617587a3a2738173a07387a175a154a150a1a471a371
private theorem box27686_31_gram3180_checked : box27686_31_gram3180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3178_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3180_run (by decide +kernel)

def box27686_31_gram3178 : Tree 12 := .split 25 0x81732173762132a06175a273217387a1762132a0a273217332a061a587a3a273a073a65376539143a072a371537143717031 1 10 (125664754436259) box27686_31_gram3179 box27686_31_gram3180
private theorem box27686_31_gram3178_checked : box27686_31_gram3178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3174_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3178_run box27686_31_gram3178_left_eq box27686_31_gram3178_right_eq box27686_31_gram3179_checked box27686_31_gram3180_checked

def box27686_31_gram3174 : Tree 12 := .split 10 0x6352527363725371327075a15471437176517031 3 7 (74960377582070) box27686_31_gram3175 box27686_31_gram3178
private theorem box27686_31_gram3174_checked : box27686_31_gram3174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3166_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3174_run box27686_31_gram3174_left_eq box27686_31_gram3174_right_eq box27686_31_gram3175_checked box27686_31_gram3178_checked

def box27686_31_gram3166 : Tree 12 := .split 0 0x0 1 7 (-41300402572187) box27686_31_gram3167 box27686_31_gram3174
theorem box27686_31_gram3166_checked : box27686_31_gram3166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3165_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3166_run box27686_31_gram3166_left_eq box27686_31_gram3166_right_eq box27686_31_gram3167_checked box27686_31_gram3174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
