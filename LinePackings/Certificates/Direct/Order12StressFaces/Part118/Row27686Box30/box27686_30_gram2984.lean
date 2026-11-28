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
private def box27686_30_gram2984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2958_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_30_gram2984_run0 : Option (Grid 12) := box27686_30_gram2984_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2984_run0_eq : (box27686_30_gram2958_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_30_gram2984_run0 := by decide +kernel

private theorem box27686_30_gram2984_run : box27686_30_gram2958_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_30_gram2984_run0 :=
  box27686_30_gram2984_run0_eq

private def box27686_30_gram2984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2984_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram2984_left : Option (Grid 12) := box27686_30_gram2984_leftRows.map Grid.ofRows
private theorem box27686_30_gram2984_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2984_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2984_left := by decide +kernel

private def box27686_30_gram2984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2984_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram2984_right : Option (Grid 12) := box27686_30_gram2984_rightRows.map Grid.ofRows
private theorem box27686_30_gram2984_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2984_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2984_right := by decide +kernel

private def box27686_30_gram2985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2984_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_30_gram2985_run0 : Option (Grid 12) := box27686_30_gram2985_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2985_run0_eq : (box27686_30_gram2984_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_30_gram2985_run0 := by decide +kernel

private theorem box27686_30_gram2985_run : box27686_30_gram2984_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_30_gram2985_run0 :=
  box27686_30_gram2985_run0_eq

private def box27686_30_gram2985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2985_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2985_left : Option (Grid 12) := box27686_30_gram2985_leftRows.map Grid.ofRows
private theorem box27686_30_gram2985_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2985_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2985_left := by decide +kernel

private def box27686_30_gram2985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2985_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2985_right : Option (Grid 12) := box27686_30_gram2985_rightRows.map Grid.ofRows
private theorem box27686_30_gram2985_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2985_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2985_right := by decide +kernel

private def box27686_30_gram2986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2985_left.bind (run row27686Orientation.signs 5 0x43a7507375a1a471a371))).map Grid.toRows)
private def box27686_30_gram2986_run0 : Option (Grid 12) := box27686_30_gram2986_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2986_run0_eq : (box27686_30_gram2985_left.bind (run row27686Orientation.signs 5 0x43a7507375a1a471a371)) = box27686_30_gram2986_run0 := by decide +kernel

private theorem box27686_30_gram2986_run : box27686_30_gram2985_left.bind (run row27686Orientation.signs 5 0x43a7507375a1a471a371) = box27686_30_gram2986_run0 :=
  box27686_30_gram2986_run0_eq

private def box27686_30_gram2986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2986_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram2986_left : Option (Grid 12) := box27686_30_gram2986_leftRows.map Grid.ofRows
private theorem box27686_30_gram2986_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2986_run0 0 0 3 7 (86332350202833) false = box27686_30_gram2986_left := by decide +kernel

private def box27686_30_gram2986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2986_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram2986_right : Option (Grid 12) := box27686_30_gram2986_rightRows.map Grid.ofRows
private theorem box27686_30_gram2986_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2986_run0 0 0 3 7 (86332350202833) true = box27686_30_gram2986_right := by decide +kernel

private def box27686_30_gram2987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2986_left.bind (run row27686Orientation.signs 9 0x21736372327076536372a072537143717031))).map Grid.toRows)
private def box27686_30_gram2987_run0 : Option (Grid 12) := box27686_30_gram2987_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2987_run0_eq : (box27686_30_gram2986_left.bind (run row27686Orientation.signs 9 0x21736372327076536372a072537143717031)) = box27686_30_gram2987_run0 := by decide +kernel

private theorem box27686_30_gram2987_run : box27686_30_gram2986_left.bind (run row27686Orientation.signs 9 0x21736372327076536372a072537143717031) = box27686_30_gram2987_run0 :=
  box27686_30_gram2987_run0_eq

private def box27686_30_gram2987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2987_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2987_left : Option (Grid 12) := box27686_30_gram2987_leftRows.map Grid.ofRows
private theorem box27686_30_gram2987_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2987_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2987_left := by decide +kernel

private def box27686_30_gram2987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2987_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2987_right : Option (Grid 12) := box27686_30_gram2987_rightRows.map Grid.ofRows
private theorem box27686_30_gram2987_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2987_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2987_right := by decide +kernel

private def box27686_30_gram2988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2987_left.bind (run row27686Orientation.signs 32 0x96b898b6967186717621984086b996b89675617521738621762184a032709840617582738073975387a19571a0517051954197315031762184a061a584938173a0738073a6537653914363525371403143a787a3527387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram2988_run0 : Option (Grid 12) := box27686_30_gram2988_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2988_run0_eq : (box27686_30_gram2987_left.bind (run row27686Orientation.signs 32 0x96b898b6967186717621984086b996b89675617521738621762184a032709840617582738073975387a19571a0517051954197315031762184a061a584938173a0738073a6537653914363525371403143a787a3527387a175a154a1a471a371)) = box27686_30_gram2988_run0 := by decide +kernel

private def box27686_30_gram2988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2988_run0.bind (run row27686Orientation.signs 16 0x96b898b6967186717621984086b996b89675617521738621762184a032709840))).map Grid.toRows)
private def box27686_30_gram2988_run32 : Option (Grid 12) := box27686_30_gram2988_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2988_run32_eq : (box27686_30_gram2988_run0.bind (run row27686Orientation.signs 16 0x96b898b6967186717621984086b996b89675617521738621762184a032709840)) = box27686_30_gram2988_run32 := by decide +kernel

private theorem box27686_30_gram2988_run : box27686_30_gram2987_left.bind (run row27686Orientation.signs 48 0x96b898b6967186717621984086b996b89675617521738621762184a032709840617582738073975387a19571a0517051954197315031762184a061a584938173a0738073a6537653914363525371403143a787a3527387a175a154a1a471a371) = box27686_30_gram2988_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96b898b6967186717621984086b996b89675617521738621762184a032709840617582738073975387a19571a0517051954197315031762184a061a584938173a0738073a6537653914363525371403143a787a3527387a175a154a1a471a371 box27686_30_gram2988_run0_eq (box27686_30_gram2988_run32_eq)

def box27686_30_gram2988 : Tree 12 := .close 48 0x96b898b6967186717621984086b996b89675617521738621762184a032709840617582738073975387a19571a0517051954197315031762184a061a584938173a0738073a6537653914363525371403143a787a3527387a175a154a1a471a371
private theorem box27686_30_gram2988_checked : box27686_30_gram2988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2987_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2988_run (by decide +kernel)

private def box27686_30_gram2989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2987_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b8967561758621762184a021a09840617581739753a05195415031762184a0974021a761a58493a27382738073a6537653914363525371403132a787a35273a07387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2989_run0 : Option (Grid 12) := box27686_30_gram2989_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2989_run0_eq : (box27686_30_gram2987_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b8967561758621762184a021a09840617581739753a05195415031762184a0974021a761a58493a27382738073a6537653914363525371403132a787a35273a07387a175a154a182a1a471a371)) = box27686_30_gram2989_run0 := by decide +kernel

private def box27686_30_gram2989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2989_run0.bind (run row27686Orientation.signs 15 0x86b996b898b6967186217621984086b996b8967561758621762184a021a0))).map Grid.toRows)
private def box27686_30_gram2989_run32 : Option (Grid 12) := box27686_30_gram2989_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2989_run32_eq : (box27686_30_gram2989_run0.bind (run row27686Orientation.signs 15 0x86b996b898b6967186217621984086b996b8967561758621762184a021a0)) = box27686_30_gram2989_run32 := by decide +kernel

private theorem box27686_30_gram2989_run : box27686_30_gram2987_right.bind (run row27686Orientation.signs 47 0x86b996b898b6967186217621984086b996b8967561758621762184a021a09840617581739753a05195415031762184a0974021a761a58493a27382738073a6537653914363525371403132a787a35273a07387a175a154a182a1a471a371) = box27686_30_gram2989_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b6967186217621984086b996b8967561758621762184a021a09840617581739753a05195415031762184a0974021a761a58493a27382738073a6537653914363525371403132a787a35273a07387a175a154a182a1a471a371 box27686_30_gram2989_run0_eq (box27686_30_gram2989_run32_eq)

def box27686_30_gram2989 : Tree 12 := .close 47 0x86b996b898b6967186217621984086b996b8967561758621762184a021a09840617581739753a05195415031762184a0974021a761a58493a27382738073a6537653914363525371403132a787a35273a07387a175a154a182a1a471a371
private theorem box27686_30_gram2989_checked : box27686_30_gram2989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2987_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2989_run (by decide +kernel)

def box27686_30_gram2987 : Tree 12 := .split 9 0x21736372327076536372a072537143717031 1 10 (125308936066736) box27686_30_gram2988 box27686_30_gram2989
private theorem box27686_30_gram2987_checked : box27686_30_gram2987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2986_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2987_run box27686_30_gram2987_left_eq box27686_30_gram2987_right_eq box27686_30_gram2988_checked box27686_30_gram2989_checked

private def box27686_30_gram2990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2986_right.bind (run row27686Orientation.signs 11 0x21736372327032a776536372a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram2990_run0 : Option (Grid 12) := box27686_30_gram2990_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2990_run0_eq : (box27686_30_gram2986_right.bind (run row27686Orientation.signs 11 0x21736372327032a776536372a072a371537143717031)) = box27686_30_gram2990_run0 := by decide +kernel

private theorem box27686_30_gram2990_run : box27686_30_gram2986_right.bind (run row27686Orientation.signs 11 0x21736372327032a776536372a072a371537143717031) = box27686_30_gram2990_run0 :=
  box27686_30_gram2990_run0_eq

private def box27686_30_gram2990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2990_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2990_left : Option (Grid 12) := box27686_30_gram2990_leftRows.map Grid.ofRows
private theorem box27686_30_gram2990_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2990_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2990_left := by decide +kernel

private def box27686_30_gram2990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2990_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2990_right : Option (Grid 12) := box27686_30_gram2990_rightRows.map Grid.ofRows
private theorem box27686_30_gram2990_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2990_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2990_right := by decide +kernel

private def box27686_30_gram2991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2990_left.bind (run row27686Orientation.signs 32 0x90a898b696718671762186b996b8967561758621762121a0a9409840617597539571a05195415031762184a0974061a58493827381738073a6537653914363525371403121a043a787a3a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram2991_run0 : Option (Grid 12) := box27686_30_gram2991_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2991_run0_eq : (box27686_30_gram2990_left.bind (run row27686Orientation.signs 32 0x90a898b696718671762186b996b8967561758621762121a0a9409840617597539571a05195415031762184a0974061a58493827381738073a6537653914363525371403121a043a787a3a2735273a07375a154a1a471a371)) = box27686_30_gram2991_run0 := by decide +kernel

private def box27686_30_gram2991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2991_run0.bind (run row27686Orientation.signs 12 0x90a898b696718671762186b996b8967561758621762121a0))).map Grid.toRows)
private def box27686_30_gram2991_run32 : Option (Grid 12) := box27686_30_gram2991_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2991_run32_eq : (box27686_30_gram2991_run0.bind (run row27686Orientation.signs 12 0x90a898b696718671762186b996b8967561758621762121a0)) = box27686_30_gram2991_run32 := by decide +kernel

private theorem box27686_30_gram2991_run : box27686_30_gram2990_left.bind (run row27686Orientation.signs 44 0x90a898b696718671762186b996b8967561758621762121a0a9409840617597539571a05195415031762184a0974061a58493827381738073a6537653914363525371403121a043a787a3a2735273a07375a154a1a471a371) = box27686_30_gram2991_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x90a898b696718671762186b996b8967561758621762121a0a9409840617597539571a05195415031762184a0974061a58493827381738073a6537653914363525371403121a043a787a3a2735273a07375a154a1a471a371 box27686_30_gram2991_run0_eq (box27686_30_gram2991_run32_eq)

def box27686_30_gram2991 : Tree 12 := .close 44 0x90a898b696718671762186b996b8967561758621762121a0a9409840617597539571a05195415031762184a0974061a58493827381738073a6537653914363525371403121a043a787a3a2735273a07375a154a1a471a371
private theorem box27686_30_gram2991_checked : box27686_30_gram2991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2990_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2991_run (by decide +kernel)

private def box27686_30_gram2992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2990_right.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b6967561759571862176219840617597539541762184a0974021a761a58493a273827381738073a65376539143635253714031213043a732a787a35273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2992_run0 : Option (Grid 12) := box27686_30_gram2992_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2992_run0_eq : (box27686_30_gram2990_right.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b6967561759571862176219840617597539541762184a0974021a761a58493a273827381738073a65376539143635253714031213043a732a787a35273a07375a154a182a1a471a371)) = box27686_30_gram2992_run0 := by decide +kernel

private def box27686_30_gram2992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2992_run0.bind (run row27686Orientation.signs 11 0x108380728162826186b996b898b69675617595718621))).map Grid.toRows)
private def box27686_30_gram2992_run32 : Option (Grid 12) := box27686_30_gram2992_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2992_run32_eq : (box27686_30_gram2992_run0.bind (run row27686Orientation.signs 11 0x108380728162826186b996b898b69675617595718621)) = box27686_30_gram2992_run32 := by decide +kernel

private theorem box27686_30_gram2992_run : box27686_30_gram2990_right.bind (run row27686Orientation.signs 43 0x108380728162826186b996b898b6967561759571862176219840617597539541762184a0974021a761a58493a273827381738073a65376539143635253714031213043a732a787a35273a07375a154a182a1a471a371) = box27686_30_gram2992_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x108380728162826186b996b898b6967561759571862176219840617597539541762184a0974021a761a58493a273827381738073a65376539143635253714031213043a732a787a35273a07375a154a182a1a471a371 box27686_30_gram2992_run0_eq (box27686_30_gram2992_run32_eq)

def box27686_30_gram2992 : Tree 12 := .close 43 0x108380728162826186b996b898b6967561759571862176219840617597539541762184a0974021a761a58493a273827381738073a65376539143635253714031213043a732a787a35273a07375a154a182a1a471a371
private theorem box27686_30_gram2992_checked : box27686_30_gram2992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2990_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2992_run (by decide +kernel)

def box27686_30_gram2990 : Tree 12 := .split 11 0x21736372327032a776536372a072a371537143717031 1 10 (125308936066736) box27686_30_gram2991 box27686_30_gram2992
private theorem box27686_30_gram2990_checked : box27686_30_gram2990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2986_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2990_run box27686_30_gram2990_left_eq box27686_30_gram2990_right_eq box27686_30_gram2991_checked box27686_30_gram2992_checked

def box27686_30_gram2986 : Tree 12 := .split 5 0x43a7507375a1a471a371 3 7 (86332350202833) box27686_30_gram2987 box27686_30_gram2990
private theorem box27686_30_gram2986_checked : box27686_30_gram2986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2985_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2986_run box27686_30_gram2986_left_eq box27686_30_gram2986_right_eq box27686_30_gram2987_checked box27686_30_gram2990_checked

private def box27686_30_gram2993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2985_right.bind (run row27686Orientation.signs 8 0x6372327075a1a4715471437176517031))).map Grid.toRows)
private def box27686_30_gram2993_run0 : Option (Grid 12) := box27686_30_gram2993_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2993_run0_eq : (box27686_30_gram2985_right.bind (run row27686Orientation.signs 8 0x6372327075a1a4715471437176517031)) = box27686_30_gram2993_run0 := by decide +kernel

private theorem box27686_30_gram2993_run : box27686_30_gram2985_right.bind (run row27686Orientation.signs 8 0x6372327075a1a4715471437176517031) = box27686_30_gram2993_run0 :=
  box27686_30_gram2993_run0_eq

private def box27686_30_gram2993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2993_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram2993_left : Option (Grid 12) := box27686_30_gram2993_leftRows.map Grid.ofRows
private theorem box27686_30_gram2993_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2993_run0 0 0 3 7 (86332350202833) false = box27686_30_gram2993_left := by decide +kernel

private def box27686_30_gram2993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2993_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram2993_right : Option (Grid 12) := box27686_30_gram2993_rightRows.map Grid.ofRows
private theorem box27686_30_gram2993_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2993_run0 0 0 3 7 (86332350202833) true = box27686_30_gram2993_right := by decide +kernel

private def box27686_30_gram2994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2993_left.bind (run row27686Orientation.signs 32 0x762161752173762132a021a76175a2732173762132a06175a273762132a0974061a5a27381732173a65376539143635287a14031327043a732a787a35273a073a072a37153717031))).map Grid.toRows)
private def box27686_30_gram2994_run0 : Option (Grid 12) := box27686_30_gram2994_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2994_run0_eq : (box27686_30_gram2993_left.bind (run row27686Orientation.signs 32 0x762161752173762132a021a76175a2732173762132a06175a273762132a0974061a5a27381732173a65376539143635287a14031327043a732a787a35273a073a072a37153717031)) = box27686_30_gram2994_run0 := by decide +kernel

private def box27686_30_gram2994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2994_run0.bind (run row27686Orientation.signs 4 0x7621617521737621))).map Grid.toRows)
private def box27686_30_gram2994_run32 : Option (Grid 12) := box27686_30_gram2994_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2994_run32_eq : (box27686_30_gram2994_run0.bind (run row27686Orientation.signs 4 0x7621617521737621)) = box27686_30_gram2994_run32 := by decide +kernel

private theorem box27686_30_gram2994_run : box27686_30_gram2993_left.bind (run row27686Orientation.signs 36 0x762161752173762132a021a76175a2732173762132a06175a273762132a0974061a5a27381732173a65376539143635287a14031327043a732a787a35273a073a072a37153717031) = box27686_30_gram2994_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x762161752173762132a021a76175a2732173762132a06175a273762132a0974061a5a27381732173a65376539143635287a14031327043a732a787a35273a073a072a37153717031 box27686_30_gram2994_run0_eq (box27686_30_gram2994_run32_eq)

private def box27686_30_gram2994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2994_run32 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2994_left : Option (Grid 12) := box27686_30_gram2994_leftRows.map Grid.ofRows
private theorem box27686_30_gram2994_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2994_run32 0 0 1 10 (125308936066736) false = box27686_30_gram2994_left := by decide +kernel

private def box27686_30_gram2994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2994_run32 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2994_right : Option (Grid 12) := box27686_30_gram2994_rightRows.map Grid.ofRows
private theorem box27686_30_gram2994_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2994_run32 0 0 1 10 (125308936066736) true = box27686_30_gram2994_right := by decide +kernel

private def box27686_30_gram2995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2994_left.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b898b6967561758173217387a186719541762198a032a0a940974096b821a798b696756175a27382738173217380739753914387a18671537140519541762198a032a0a94043a721a7617587a3a2738173a0738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram2995_run0 : Option (Grid 12) := box27686_30_gram2995_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2995_run0_eq : (box27686_30_gram2994_left.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b898b6967561758173217387a186719541762198a032a0a940974096b821a798b696756175a27382738173217380739753914387a18671537140519541762198a032a0a94043a721a7617587a3a2738173a0738073507387a175a154a150a1a471a371)) = box27686_30_gram2995_run0 := by decide +kernel

private def box27686_30_gram2995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2995_run0.bind (run row27686Orientation.signs 22 0x71a3a382826186b996b898b6967561758173217387a186719541762198a032a0a940974096b821a798b69675))).map Grid.toRows)
private def box27686_30_gram2995_run32 : Option (Grid 12) := box27686_30_gram2995_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2995_run32_eq : (box27686_30_gram2995_run0.bind (run row27686Orientation.signs 22 0x71a3a382826186b996b898b6967561758173217387a186719541762198a032a0a940974096b821a798b69675)) = box27686_30_gram2995_run32 := by decide +kernel

private theorem box27686_30_gram2995_run : box27686_30_gram2994_left.bind (run row27686Orientation.signs 54 0x71a3a382826186b996b898b6967561758173217387a186719541762198a032a0a940974096b821a798b696756175a27382738173217380739753914387a18671537140519541762198a032a0a94043a721a7617587a3a2738173a0738073507387a175a154a150a1a471a371) = box27686_30_gram2995_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x71a3a382826186b996b898b6967561758173217387a186719541762198a032a0a940974096b821a798b696756175a27382738173217380739753914387a18671537140519541762198a032a0a94043a721a7617587a3a2738173a0738073507387a175a154a150a1a471a371 box27686_30_gram2995_run0_eq (box27686_30_gram2995_run32_eq)

def box27686_30_gram2995 : Tree 12 := .close 54 0x71a3a382826186b996b898b6967561758173217387a186719541762198a032a0a940974096b821a798b696756175a27382738173217380739753914387a18671537140519541762198a032a0a94043a721a7617587a3a2738173a0738073507387a175a154a150a1a471a371
private theorem box27686_30_gram2995_checked : box27686_30_gram2995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2994_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2995_run (by decide +kernel)

private def box27686_30_gram2996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2994_right.bind (run row27686Orientation.signs 30 0x816286b996b882a721a798b696756175a27382739753867153719541762198a032a0a940213032a721a7617587a38173a073807387a175a154a1a371))).map Grid.toRows)
private def box27686_30_gram2996_run0 : Option (Grid 12) := box27686_30_gram2996_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2996_run0_eq : (box27686_30_gram2994_right.bind (run row27686Orientation.signs 30 0x816286b996b882a721a798b696756175a27382739753867153719541762198a032a0a940213032a721a7617587a38173a073807387a175a154a1a371)) = box27686_30_gram2996_run0 := by decide +kernel

private theorem box27686_30_gram2996_run : box27686_30_gram2994_right.bind (run row27686Orientation.signs 30 0x816286b996b882a721a798b696756175a27382739753867153719541762198a032a0a940213032a721a7617587a38173a073807387a175a154a1a371) = box27686_30_gram2996_run0 :=
  box27686_30_gram2996_run0_eq

def box27686_30_gram2996 : Tree 12 := .close 30 0x816286b996b882a721a798b696756175a27382739753867153719541762198a032a0a940213032a721a7617587a38173a073807387a175a154a1a371
private theorem box27686_30_gram2996_checked : box27686_30_gram2996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2994_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2996_run (by decide +kernel)

def box27686_30_gram2994 : Tree 12 := .split 36 0x762161752173762132a021a76175a2732173762132a06175a273762132a0974061a5a27381732173a65376539143635287a14031327043a732a787a35273a073a072a37153717031 1 10 (125308936066736) box27686_30_gram2995 box27686_30_gram2996
private theorem box27686_30_gram2994_checked : box27686_30_gram2994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2993_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2994_run box27686_30_gram2994_left_eq box27686_30_gram2994_right_eq box27686_30_gram2995_checked box27686_30_gram2996_checked

private def box27686_30_gram2997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2993_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762186b996b821a798b66175a273967186717621213096b898b6967561758671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a2738173a6539143635287a150a132a043a732a787a3a2735273a0735073a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram2997_run0 : Option (Grid 12) := box27686_30_gram2997_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2997_run0_eq : (box27686_30_gram2993_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762186b996b821a798b66175a273967186717621213096b898b6967561758671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a2738173a6539143635287a150a132a043a732a787a3a2735273a0735073a072a371537143717031)) = box27686_30_gram2997_run0 := by decide +kernel

private def box27686_30_gram2997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2997_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967186716371762186b996b821a798b66175a273967186717621213096b898b6967561758671762198a032a0a9409740213021a76175))).map Grid.toRows)
private def box27686_30_gram2997_run32 : Option (Grid 12) := box27686_30_gram2997_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2997_run32_eq : (box27686_30_gram2997_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967186716371762186b996b821a798b66175a273967186717621213096b898b6967561758671762198a032a0a9409740213021a76175)) = box27686_30_gram2997_run32 := by decide +kernel

private theorem box27686_30_gram2997_run : box27686_30_gram2993_right.bind (run row27686Orientation.signs 63 0x63b996b8b39898b6967186716371762186b996b821a798b66175a273967186717621213096b898b6967561758671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a2738173a6539143635287a150a132a043a732a787a3a2735273a0735073a072a371537143717031) = box27686_30_gram2997_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x63b996b8b39898b6967186716371762186b996b821a798b66175a273967186717621213096b898b6967561758671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a2738173a6539143635287a150a132a043a732a787a3a2735273a0735073a072a371537143717031 box27686_30_gram2997_run0_eq (box27686_30_gram2997_run32_eq)

def box27686_30_gram2997 : Tree 12 := .close 63 0x63b996b8b39898b6967186716371762186b996b821a798b66175a273967186717621213096b898b6967561758671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a2738173a6539143635287a150a132a043a732a787a3a2735273a0735073a072a371537143717031
private theorem box27686_30_gram2997_checked : box27686_30_gram2997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2993_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2997_run (by decide +kernel)

def box27686_30_gram2993 : Tree 12 := .split 8 0x6372327075a1a4715471437176517031 3 7 (86332350202833) box27686_30_gram2994 box27686_30_gram2997
private theorem box27686_30_gram2993_checked : box27686_30_gram2993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2985_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2993_run box27686_30_gram2993_left_eq box27686_30_gram2993_right_eq box27686_30_gram2994_checked box27686_30_gram2997_checked

def box27686_30_gram2985 : Tree 12 := .split 1 0x54a1 1 7 (-40828986136859) box27686_30_gram2986 box27686_30_gram2993
private theorem box27686_30_gram2985_checked : box27686_30_gram2985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2984_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2985_run box27686_30_gram2985_left_eq box27686_30_gram2985_right_eq box27686_30_gram2986_checked box27686_30_gram2993_checked

private def box27686_30_gram2998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2984_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_30_gram2998_run0 : Option (Grid 12) := box27686_30_gram2998_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2998_run0_eq : (box27686_30_gram2984_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_30_gram2998_run0 := by decide +kernel

private theorem box27686_30_gram2998_run : box27686_30_gram2984_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_30_gram2998_run0 :=
  box27686_30_gram2998_run0_eq

private def box27686_30_gram2998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2998_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2998_left : Option (Grid 12) := box27686_30_gram2998_leftRows.map Grid.ofRows
private theorem box27686_30_gram2998_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2998_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2998_left := by decide +kernel

private def box27686_30_gram2998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2998_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2998_right : Option (Grid 12) := box27686_30_gram2998_rightRows.map Grid.ofRows
private theorem box27686_30_gram2998_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2998_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2998_right := by decide +kernel

private def box27686_30_gram2999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2998_left.bind (run row27686Orientation.signs 9 0x76536372547153713270507375a1a4717031))).map Grid.toRows)
private def box27686_30_gram2999_run0 : Option (Grid 12) := box27686_30_gram2999_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2999_run0_eq : (box27686_30_gram2998_left.bind (run row27686Orientation.signs 9 0x76536372547153713270507375a1a4717031)) = box27686_30_gram2999_run0 := by decide +kernel

private theorem box27686_30_gram2999_run : box27686_30_gram2998_left.bind (run row27686Orientation.signs 9 0x76536372547153713270507375a1a4717031) = box27686_30_gram2999_run0 :=
  box27686_30_gram2999_run0_eq

private def box27686_30_gram2999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2999_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram2999_left : Option (Grid 12) := box27686_30_gram2999_leftRows.map Grid.ofRows
private theorem box27686_30_gram2999_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2999_run0 0 0 3 7 (86332350202833) false = box27686_30_gram2999_left := by decide +kernel

private def box27686_30_gram2999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2999_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram2999_right : Option (Grid 12) := box27686_30_gram2999_rightRows.map Grid.ofRows
private theorem box27686_30_gram2999_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2999_run0 0 0 3 7 (86332350202833) true = box27686_30_gram2999_right := by decide +kernel

private def box27686_30_gram3000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2999_left.bind (run row27686Orientation.signs 30 0x32a021306175a273762132a09740213021a761a5a2738273a65376536352a051954150314031327032a787a3527391436372a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram3000_run0 : Option (Grid 12) := box27686_30_gram3000_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3000_run0_eq : (box27686_30_gram2999_left.bind (run row27686Orientation.signs 30 0x32a021306175a273762132a09740213021a761a5a2738273a65376536352a051954150314031327032a787a3527391436372a072a371537143717031)) = box27686_30_gram3000_run0 := by decide +kernel

private theorem box27686_30_gram3000_run : box27686_30_gram2999_left.bind (run row27686Orientation.signs 30 0x32a021306175a273762132a09740213021a761a5a2738273a65376536352a051954150314031327032a787a3527391436372a072a371537143717031) = box27686_30_gram3000_run0 :=
  box27686_30_gram3000_run0_eq

private def box27686_30_gram3000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3000_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram3000_left : Option (Grid 12) := box27686_30_gram3000_leftRows.map Grid.ofRows
private theorem box27686_30_gram3000_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3000_run0 0 0 1 10 (136536296550634) false = box27686_30_gram3000_left := by decide +kernel

private def box27686_30_gram3000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3000_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram3000_right : Option (Grid 12) := box27686_30_gram3000_rightRows.map Grid.ofRows
private theorem box27686_30_gram3000_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3000_run0 0 0 1 10 (136536296550634) true = box27686_30_gram3000_right := by decide +kernel

private def box27686_30_gram3001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3000_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a2a3828732967182618621762198a032a086b996b821a798b66175a2738273817380739753914382a19671537195418621762198a032a0a94043a721a7617587a382a380a3a2738073975387a175a154a182a1a471a371a0517621))).map Grid.toRows)
private def box27686_30_gram3001_run0 : Option (Grid 12) := box27686_30_gram3001_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3001_run0_eq : (box27686_30_gram3000_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a2a3828732967182618621762198a032a086b996b821a798b66175a2738273817380739753914382a19671537195418621762198a032a0a94043a721a7617587a382a380a3a2738073975387a175a154a182a1a471a371a0517621)) = box27686_30_gram3001_run0 := by decide +kernel

private def box27686_30_gram3001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3001_run0.bind (run row27686Orientation.signs 18 0x409884a798b687a380a2a3828732967182618621762198a032a086b996b821a798b66175))).map Grid.toRows)
private def box27686_30_gram3001_run32 : Option (Grid 12) := box27686_30_gram3001_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3001_run32_eq : (box27686_30_gram3001_run0.bind (run row27686Orientation.signs 18 0x409884a798b687a380a2a3828732967182618621762198a032a086b996b821a798b66175)) = box27686_30_gram3001_run32 := by decide +kernel

private theorem box27686_30_gram3001_run : box27686_30_gram3000_left.bind (run row27686Orientation.signs 50 0x409884a798b687a380a2a3828732967182618621762198a032a086b996b821a798b66175a2738273817380739753914382a19671537195418621762198a032a0a94043a721a7617587a382a380a3a2738073975387a175a154a182a1a471a371a0517621) = box27686_30_gram3001_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x409884a798b687a380a2a3828732967182618621762198a032a086b996b821a798b66175a2738273817380739753914382a19671537195418621762198a032a0a94043a721a7617587a382a380a3a2738073975387a175a154a182a1a471a371a0517621 box27686_30_gram3001_run0_eq (box27686_30_gram3001_run32_eq)

def box27686_30_gram3001 : Tree 12 := .close 50 0x409884a798b687a380a2a3828732967182618621762198a032a086b996b821a798b66175a2738273817380739753914382a19671537195418621762198a032a0a94043a721a7617587a382a380a3a2738073975387a175a154a182a1a471a371a0517621
private theorem box27686_30_gram3001_checked : box27686_30_gram3001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3000_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3001_run (by decide +kernel)

private def box27686_30_gram3002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3000_right.bind (run row27686Orientation.signs 32 0x409884a798b687a396a386a380a3a372a621a3216321a02198a02130321086b996b821a798b6617580a38673a273a372967163717621632198a032a0a9402130321032a721a7617587a3a2738073975387a175a1a371a0517621))).map Grid.toRows)
private def box27686_30_gram3002_run0 : Option (Grid 12) := box27686_30_gram3002_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3002_run0_eq : (box27686_30_gram3000_right.bind (run row27686Orientation.signs 32 0x409884a798b687a396a386a380a3a372a621a3216321a02198a02130321086b996b821a798b6617580a38673a273a372967163717621632198a032a0a9402130321032a721a7617587a3a2738073975387a175a1a371a0517621)) = box27686_30_gram3002_run0 := by decide +kernel

private def box27686_30_gram3002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3002_run0.bind (run row27686Orientation.signs 13 0x409884a798b687a396a386a380a3a372a621a3216321a02198a0))).map Grid.toRows)
private def box27686_30_gram3002_run32 : Option (Grid 12) := box27686_30_gram3002_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3002_run32_eq : (box27686_30_gram3002_run0.bind (run row27686Orientation.signs 13 0x409884a798b687a396a386a380a3a372a621a3216321a02198a0)) = box27686_30_gram3002_run32 := by decide +kernel

private theorem box27686_30_gram3002_run : box27686_30_gram3000_right.bind (run row27686Orientation.signs 45 0x409884a798b687a396a386a380a3a372a621a3216321a02198a02130321086b996b821a798b6617580a38673a273a372967163717621632198a032a0a9402130321032a721a7617587a3a2738073975387a175a1a371a0517621) = box27686_30_gram3002_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409884a798b687a396a386a380a3a372a621a3216321a02198a02130321086b996b821a798b6617580a38673a273a372967163717621632198a032a0a9402130321032a721a7617587a3a2738073975387a175a1a371a0517621 box27686_30_gram3002_run0_eq (box27686_30_gram3002_run32_eq)

def box27686_30_gram3002 : Tree 12 := .close 45 0x409884a798b687a396a386a380a3a372a621a3216321a02198a02130321086b996b821a798b6617580a38673a273a372967163717621632198a032a0a9402130321032a721a7617587a3a2738073975387a175a1a371a0517621
private theorem box27686_30_gram3002_checked : box27686_30_gram3002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3000_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3002_run (by decide +kernel)

def box27686_30_gram3000 : Tree 12 := .split 30 0x32a021306175a273762132a09740213021a761a5a2738273a65376536352a051954150314031327032a787a3527391436372a072a371537143717031 1 10 (136536296550634) box27686_30_gram3001 box27686_30_gram3002
private theorem box27686_30_gram3000_checked : box27686_30_gram3000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2999_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3000_run box27686_30_gram3000_left_eq box27686_30_gram3000_right_eq box27686_30_gram3001_checked box27686_30_gram3002_checked

private def box27686_30_gram3003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2999_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6967182618621762198a02130321086b996b821a798b661a582a3a2738073a37282a1a67196718621762198a032a0213021a7617587a382a3a27382738073a37282a1762132a0213021a7617587a3a273a372762132a0a9409740213021a7a2739753765363526152a0519541503140313270213032a721a7a273527391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram3003_run0 : Option (Grid 12) := box27686_30_gram3003_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3003_run0_eq : (box27686_30_gram2999_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6967182618621762198a02130321086b996b821a798b661a582a3a2738073a37282a1a67196718621762198a032a0213021a7617587a382a3a27382738073a37282a1762132a0213021a7617587a3a273a372762132a0a9409740213021a7a2739753765363526152a0519541503140313270213032a721a7a273527391436372a072a3715371437170313270)) = box27686_30_gram3003_run0 := by decide +kernel

private def box27686_30_gram3003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3003_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b6967182618621762198a02130321086b996b821a798b661a582a3a2738073a37282a1a67196718621762198a032a0213021a7617587a382a3a27382738073a37282a1762132a0213021a76175))).map Grid.toRows)
private def box27686_30_gram3003_run32 : Option (Grid 12) := box27686_30_gram3003_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3003_run32_eq : (box27686_30_gram3003_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b6967182618621762198a02130321086b996b821a798b661a582a3a2738073a37282a1a67196718621762198a032a0213021a7617587a382a3a27382738073a37282a1762132a0213021a76175)) = box27686_30_gram3003_run32 := by decide +kernel

private def box27686_30_gram3003_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3003_run32.bind (run row27686Orientation.signs 10 0x862186b996b898b6967182618621762198a02130))).map Grid.toRows)
private def box27686_30_gram3003_run64 : Option (Grid 12) := box27686_30_gram3003_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3003_run64_eq : (box27686_30_gram3003_run32.bind (run row27686Orientation.signs 10 0x862186b996b898b6967182618621762198a02130)) = box27686_30_gram3003_run64 := by decide +kernel

private theorem box27686_30_gram3003_run : box27686_30_gram2999_right.bind (run row27686Orientation.signs 74 0x862186b996b898b6967182618621762198a02130321086b996b821a798b661a582a3a2738073a37282a1a67196718621762198a032a0213021a7617587a382a3a27382738073a37282a1762132a0213021a7617587a3a273a372762132a0a9409740213021a7a2739753765363526152a0519541503140313270213032a721a7a273527391436372a072a3715371437170313270) = box27686_30_gram3003_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x862186b996b898b6967182618621762198a02130321086b996b821a798b661a582a3a2738073a37282a1a67196718621762198a032a0213021a7617587a382a3a27382738073a37282a1762132a0213021a7617587a3a273a372762132a0a9409740213021a7a2739753765363526152a0519541503140313270213032a721a7a273527391436372a072a3715371437170313270 box27686_30_gram3003_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x862186b996b898b6967182618621762198a02130321086b996b821a798b661a582a3a2738073a37282a1a67196718621762198a032a0213021a7617587a382a3a27382738073a37282a1762132a0213021a76175 box27686_30_gram3003_run32_eq (box27686_30_gram3003_run64_eq))

def box27686_30_gram3003 : Tree 12 := .close 74 0x862186b996b898b6967182618621762198a02130321086b996b821a798b661a582a3a2738073a37282a1a67196718621762198a032a0213021a7617587a382a3a27382738073a37282a1762132a0213021a7617587a3a273a372762132a0a9409740213021a7a2739753765363526152a0519541503140313270213032a721a7a273527391436372a072a3715371437170313270
private theorem box27686_30_gram3003_checked : box27686_30_gram3003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2999_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3003_run (by decide +kernel)

def box27686_30_gram2999 : Tree 12 := .split 9 0x76536372547153713270507375a1a4717031 3 7 (86332350202833) box27686_30_gram3000 box27686_30_gram3003
private theorem box27686_30_gram2999_checked : box27686_30_gram2999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2998_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2999_run box27686_30_gram2999_left_eq box27686_30_gram2999_right_eq box27686_30_gram3000_checked box27686_30_gram3003_checked

private def box27686_30_gram3004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2998_right.bind (run row27686Orientation.signs 31 0x10a3a073a372a072a32170212130321032a721a7a273a372a271a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_30_gram3004_run0 : Option (Grid 12) := box27686_30_gram3004_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3004_run0_eq : (box27686_30_gram2998_right.bind (run row27686Orientation.signs 31 0x10a3a073a372a072a32170212130321032a721a7a273a372a271a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031)) = box27686_30_gram3004_run0 := by decide +kernel

private theorem box27686_30_gram3004_run : box27686_30_gram2998_right.bind (run row27686Orientation.signs 31 0x10a3a073a372a072a32170212130321032a721a7a273a372a271a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031) = box27686_30_gram3004_run0 :=
  box27686_30_gram3004_run0_eq

def box27686_30_gram3004 : Tree 12 := .close 31 0x10a3a073a372a072a32170212130321032a721a7a273a372a271a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031
private theorem box27686_30_gram3004_checked : box27686_30_gram3004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2998_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3004_run (by decide +kernel)

def box27686_30_gram2998 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-40828986136859) box27686_30_gram2999 box27686_30_gram3004
private theorem box27686_30_gram2998_checked : box27686_30_gram2998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2984_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2998_run box27686_30_gram2998_left_eq box27686_30_gram2998_right_eq box27686_30_gram2999_checked box27686_30_gram3004_checked

def box27686_30_gram2984 : Tree 12 := .split 2 0x32707031 1 10 (130922616308685) box27686_30_gram2985 box27686_30_gram2998
theorem box27686_30_gram2984_checked : box27686_30_gram2984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2958_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2984_run box27686_30_gram2984_left_eq box27686_30_gram2984_right_eq box27686_30_gram2985_checked box27686_30_gram2998_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
