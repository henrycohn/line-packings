module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram988_left.bind (run row27686Orientation.signs 10 0xa03192309541a341a93132705073547143717031))).map Grid.toRows)
private def box27686_15_gram989_run0 : Option (Grid 12) := box27686_15_gram989_run0Rows.map Grid.ofRows
private theorem box27686_15_gram989_run0_eq : (box27686_15_gram988_left.bind (run row27686Orientation.signs 10 0xa03192309541a341a93132705073547143717031)) = box27686_15_gram989_run0 := by decide +kernel

private theorem box27686_15_gram989_run : box27686_15_gram988_left.bind (run row27686Orientation.signs 10 0xa03192309541a341a93132705073547143717031) = box27686_15_gram989_run0 :=
  box27686_15_gram989_run0_eq

private def box27686_15_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram989_run0 0 0 1 10 (181328517480764) false).map Grid.toRows)
private def box27686_15_gram989_left : Option (Grid 12) := box27686_15_gram989_leftRows.map Grid.ofRows
private theorem box27686_15_gram989_left_eq : splitChild? row27686Orientation.signs box27686_15_gram989_run0 0 0 1 10 (181328517480764) false = box27686_15_gram989_left := by decide +kernel

private def box27686_15_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram989_run0 0 0 1 10 (181328517480764) true).map Grid.toRows)
private def box27686_15_gram989_right : Option (Grid 12) := box27686_15_gram989_rightRows.map Grid.ofRows
private theorem box27686_15_gram989_right_eq : splitChild? row27686Orientation.signs box27686_15_gram989_run0 0 0 1 10 (181328517480764) true = box27686_15_gram989_right := by decide +kernel

private def box27686_15_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram989_left.bind (run row27686Orientation.signs 11 0x43a798a397a3a341a94043a7a341403143a7a471a051))).map Grid.toRows)
private def box27686_15_gram990_run0 : Option (Grid 12) := box27686_15_gram990_run0Rows.map Grid.ofRows
private theorem box27686_15_gram990_run0_eq : (box27686_15_gram989_left.bind (run row27686Orientation.signs 11 0x43a798a397a3a341a94043a7a341403143a7a471a051)) = box27686_15_gram990_run0 := by decide +kernel

private theorem box27686_15_gram990_run : box27686_15_gram989_left.bind (run row27686Orientation.signs 11 0x43a798a397a3a341a94043a7a341403143a7a471a051) = box27686_15_gram990_run0 :=
  box27686_15_gram990_run0_eq

private def box27686_15_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram990_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram990_left : Option (Grid 12) := box27686_15_gram990_leftRows.map Grid.ofRows
private theorem box27686_15_gram990_left_eq : splitChild? row27686Orientation.signs box27686_15_gram990_run0 0 0 3 7 (27468391284405) false = box27686_15_gram990_left := by decide +kernel

private def box27686_15_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram990_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram990_right : Option (Grid 12) := box27686_15_gram990_rightRows.map Grid.ofRows
private theorem box27686_15_gram990_right_eq : splitChild? row27686Orientation.signs box27686_15_gram990_run0 0 0 3 7 (27468391284405) true = box27686_15_gram990_right := by decide +kernel

private def box27686_15_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram990_left.bind (run row27686Orientation.signs 8 0x98408493984080738471403184a787a3))).map Grid.toRows)
private def box27686_15_gram991_run0 : Option (Grid 12) := box27686_15_gram991_run0Rows.map Grid.ofRows
private theorem box27686_15_gram991_run0_eq : (box27686_15_gram990_left.bind (run row27686Orientation.signs 8 0x98408493984080738471403184a787a3)) = box27686_15_gram991_run0 := by decide +kernel

private theorem box27686_15_gram991_run : box27686_15_gram990_left.bind (run row27686Orientation.signs 8 0x98408493984080738471403184a787a3) = box27686_15_gram991_run0 :=
  box27686_15_gram991_run0_eq

private def box27686_15_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram991_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram991_left : Option (Grid 12) := box27686_15_gram991_leftRows.map Grid.ofRows
private theorem box27686_15_gram991_left_eq : splitChild? row27686Orientation.signs box27686_15_gram991_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram991_left := by decide +kernel

private def box27686_15_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram991_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram991_right : Option (Grid 12) := box27686_15_gram991_rightRows.map Grid.ofRows
private theorem box27686_15_gram991_right_eq : splitChild? row27686Orientation.signs box27686_15_gram991_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram991_right := by decide +kernel

private def box27686_15_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram991_left.bind (run row27686Orientation.signs 32 0x52b6b573b792b56292a0b7a8b2a8b39852b6b2659873b57382735273b792ba32a051503192a09740b7a8b375b26575a3ba83b783a973b573527390735371a0515031b7a8b3988793ba83b78398739740b39875a38793987390735371974087a375a392a3a983a27390735371a34140313270974075a3a47143717031))).map Grid.toRows)
private def box27686_15_gram992_run0 : Option (Grid 12) := box27686_15_gram992_run0Rows.map Grid.ofRows
private theorem box27686_15_gram992_run0_eq : (box27686_15_gram991_left.bind (run row27686Orientation.signs 32 0x52b6b573b792b56292a0b7a8b2a8b39852b6b2659873b57382735273b792ba32a051503192a09740b7a8b375b26575a3ba83b783a973b573527390735371a0515031b7a8b3988793ba83b78398739740b39875a38793987390735371974087a375a392a3a983a27390735371a34140313270974075a3a47143717031)) = box27686_15_gram992_run0 := by decide +kernel

private def box27686_15_gram992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram992_run0.bind (run row27686Orientation.signs 30 0x52b6b573b792b56292a0b7a8b2a8b39852b6b2659873b57382735273b792ba32a051503192a09740b7a8b375b26575a3ba83b783a973b57352739073))).map Grid.toRows)
private def box27686_15_gram992_run32 : Option (Grid 12) := box27686_15_gram992_run32Rows.map Grid.ofRows
private theorem box27686_15_gram992_run32_eq : (box27686_15_gram992_run0.bind (run row27686Orientation.signs 30 0x52b6b573b792b56292a0b7a8b2a8b39852b6b2659873b57382735273b792ba32a051503192a09740b7a8b375b26575a3ba83b783a973b57352739073)) = box27686_15_gram992_run32 := by decide +kernel

private theorem box27686_15_gram992_run : box27686_15_gram991_left.bind (run row27686Orientation.signs 62 0x52b6b573b792b56292a0b7a8b2a8b39852b6b2659873b57382735273b792ba32a051503192a09740b7a8b375b26575a3ba83b783a973b573527390735371a0515031b7a8b3988793ba83b78398739740b39875a38793987390735371974087a375a392a3a983a27390735371a34140313270974075a3a47143717031) = box27686_15_gram992_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x52b6b573b792b56292a0b7a8b2a8b39852b6b2659873b57382735273b792ba32a051503192a09740b7a8b375b26575a3ba83b783a973b573527390735371a0515031b7a8b3988793ba83b78398739740b39875a38793987390735371974087a375a392a3a983a27390735371a34140313270974075a3a47143717031 box27686_15_gram992_run0_eq (box27686_15_gram992_run32_eq)

def box27686_15_gram992 : Tree 12 := .close 62 0x52b6b573b792b56292a0b7a8b2a8b39852b6b2659873b57382735273b792ba32a051503192a09740b7a8b375b26575a3ba83b783a973b573527390735371a0515031b7a8b3988793ba83b78398739740b39875a38793987390735371974087a375a392a3a983a27390735371a34140313270974075a3a47143717031
private theorem box27686_15_gram992_checked : box27686_15_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram991_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram992_run (by decide +kernel)

private def box27686_15_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram991_right.bind (run row27686Orientation.signs 16 0xb39898735031974090a35371a94087a375a3a073a34140313270a47143717031))).map Grid.toRows)
private def box27686_15_gram993_run0 : Option (Grid 12) := box27686_15_gram993_run0Rows.map Grid.ofRows
private theorem box27686_15_gram993_run0_eq : (box27686_15_gram991_right.bind (run row27686Orientation.signs 16 0xb39898735031974090a35371a94087a375a3a073a34140313270a47143717031)) = box27686_15_gram993_run0 := by decide +kernel

private theorem box27686_15_gram993_run : box27686_15_gram991_right.bind (run row27686Orientation.signs 16 0xb39898735031974090a35371a94087a375a3a073a34140313270a47143717031) = box27686_15_gram993_run0 :=
  box27686_15_gram993_run0_eq

private def box27686_15_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram993_run0 0 0 1 10 (170904094574763) false).map Grid.toRows)
private def box27686_15_gram993_left : Option (Grid 12) := box27686_15_gram993_leftRows.map Grid.ofRows
private theorem box27686_15_gram993_left_eq : splitChild? row27686Orientation.signs box27686_15_gram993_run0 0 0 1 10 (170904094574763) false = box27686_15_gram993_left := by decide +kernel

private def box27686_15_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram993_run0 0 0 1 10 (170904094574763) true).map Grid.toRows)
private def box27686_15_gram993_right : Option (Grid 12) := box27686_15_gram993_rightRows.map Grid.ofRows
private theorem box27686_15_gram993_right_eq : splitChild? row27686Orientation.signs box27686_15_gram993_run0 0 0 1 10 (170904094574763) true = box27686_15_gram993_right := by decide +kernel

private def box27686_15_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram993_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5987382739671a651a6218621762132a0974061a576a24031a62161a5a675a27382732173a653914363525371a34132a0914043a787a375a381a390a3a27352736372a34132a0a940a27375a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram994_run0 : Option (Grid 12) := box27686_15_gram994_run0Rows.map Grid.ofRows
private theorem box27686_15_gram994_run0_eq : (box27686_15_gram993_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5987382739671a651a6218621762132a0974061a576a24031a62161a5a675a27382732173a653914363525371a34132a0914043a787a375a381a390a3a27352736372a34132a0a940a27375a1a471a051a341)) = box27686_15_gram994_run0 := by decide +kernel

private def box27686_15_gram994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram994_run0.bind (run row27686Orientation.signs 15 0x8691862186b996b898b661a5987382739671a651a6218621762132a09740))).map Grid.toRows)
private def box27686_15_gram994_run32 : Option (Grid 12) := box27686_15_gram994_run32Rows.map Grid.ofRows
private theorem box27686_15_gram994_run32_eq : (box27686_15_gram994_run0.bind (run row27686Orientation.signs 15 0x8691862186b996b898b661a5987382739671a651a6218621762132a09740)) = box27686_15_gram994_run32 := by decide +kernel

private theorem box27686_15_gram994_run : box27686_15_gram993_left.bind (run row27686Orientation.signs 47 0x8691862186b996b898b661a5987382739671a651a6218621762132a0974061a576a24031a62161a5a675a27382732173a653914363525371a34132a0914043a787a375a381a390a3a27352736372a34132a0a940a27375a1a471a051a341) = box27686_15_gram994_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x8691862186b996b898b661a5987382739671a651a6218621762132a0974061a576a24031a62161a5a675a27382732173a653914363525371a34132a0914043a787a375a381a390a3a27352736372a34132a0a940a27375a1a471a051a341 box27686_15_gram994_run0_eq (box27686_15_gram994_run32_eq)

def box27686_15_gram994 : Tree 12 := .close 47 0x8691862186b996b898b661a5987382739671a651a6218621762132a0974061a576a24031a62161a5a675a27382732173a653914363525371a34132a0914043a787a375a381a390a3a27352736372a34132a0a940a27375a1a471a051a341
private theorem box27686_15_gram994_checked : box27686_15_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram993_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram994_run (by decide +kernel)

private def box27686_15_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram993_right.bind (run row27686Orientation.signs 32 0xb562b571b7a8b2a8b1a8b198b26552a381a3ba93b193b573a2738273914387a15371a34132a0a9409840b7a8b3a884a743a787a375a381a390a380a3ba83a983b783a27387a182a180a1a471a051a341a031))).map Grid.toRows)
private def box27686_15_gram995_run0 : Option (Grid 12) := box27686_15_gram995_run0Rows.map Grid.ofRows
private theorem box27686_15_gram995_run0_eq : (box27686_15_gram993_right.bind (run row27686Orientation.signs 32 0xb562b571b7a8b2a8b1a8b198b26552a381a3ba93b193b573a2738273914387a15371a34132a0a9409840b7a8b3a884a743a787a375a381a390a380a3ba83a983b783a27387a182a180a1a471a051a341a031)) = box27686_15_gram995_run0 := by decide +kernel

private def box27686_15_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram995_run0.bind (run row27686Orientation.signs 9 0xb562b571b7a8b2a8b1a8b198b26552a381a3))).map Grid.toRows)
private def box27686_15_gram995_run32 : Option (Grid 12) := box27686_15_gram995_run32Rows.map Grid.ofRows
private theorem box27686_15_gram995_run32_eq : (box27686_15_gram995_run0.bind (run row27686Orientation.signs 9 0xb562b571b7a8b2a8b1a8b198b26552a381a3)) = box27686_15_gram995_run32 := by decide +kernel

private theorem box27686_15_gram995_run : box27686_15_gram993_right.bind (run row27686Orientation.signs 41 0xb562b571b7a8b2a8b1a8b198b26552a381a3ba93b193b573a2738273914387a15371a34132a0a9409840b7a8b3a884a743a787a375a381a390a380a3ba83a983b783a27387a182a180a1a471a051a341a031) = box27686_15_gram995_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb562b571b7a8b2a8b1a8b198b26552a381a3ba93b193b573a2738273914387a15371a34132a0a9409840b7a8b3a884a743a787a375a381a390a380a3ba83a983b783a27387a182a180a1a471a051a341a031 box27686_15_gram995_run0_eq (box27686_15_gram995_run32_eq)

def box27686_15_gram995 : Tree 12 := .close 41 0xb562b571b7a8b2a8b1a8b198b26552a381a3ba93b193b573a2738273914387a15371a34132a0a9409840b7a8b3a884a743a787a375a381a390a380a3ba83a983b783a27387a182a180a1a471a051a341a031
private theorem box27686_15_gram995_checked : box27686_15_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram993_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram995_run (by decide +kernel)

def box27686_15_gram993 : Tree 12 := .split 16 0xb39898735031974090a35371a94087a375a3a073a34140313270a47143717031 1 10 (170904094574763) box27686_15_gram994 box27686_15_gram995
private theorem box27686_15_gram993_checked : box27686_15_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram991_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram993_run box27686_15_gram993_left_eq box27686_15_gram993_right_eq box27686_15_gram994_checked box27686_15_gram995_checked

def box27686_15_gram991 : Tree 12 := .split 8 0x98408493984080738471403184a787a3 1 7 (-102650048262245) box27686_15_gram992 box27686_15_gram993
private theorem box27686_15_gram991_checked : box27686_15_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram990_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram991_run box27686_15_gram991_left_eq box27686_15_gram991_right_eq box27686_15_gram992_checked box27686_15_gram993_checked

private def box27686_15_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram990_right.bind (run row27686Orientation.signs 29 0x9740a051a3415031403143a787a3a273a34132a0984043a775a38493a273807384715371a051a341403132a084a743a787a375a3a27350737031))).map Grid.toRows)
private def box27686_15_gram996_run0 : Option (Grid 12) := box27686_15_gram996_run0Rows.map Grid.ofRows
private theorem box27686_15_gram996_run0_eq : (box27686_15_gram990_right.bind (run row27686Orientation.signs 29 0x9740a051a3415031403143a787a3a273a34132a0984043a775a38493a273807384715371a051a341403132a084a743a787a375a3a27350737031)) = box27686_15_gram996_run0 := by decide +kernel

private theorem box27686_15_gram996_run : box27686_15_gram990_right.bind (run row27686Orientation.signs 29 0x9740a051a3415031403143a787a3a273a34132a0984043a775a38493a273807384715371a051a341403132a084a743a787a375a3a27350737031) = box27686_15_gram996_run0 :=
  box27686_15_gram996_run0_eq

private def box27686_15_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram996_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram996_left : Option (Grid 12) := box27686_15_gram996_leftRows.map Grid.ofRows
private theorem box27686_15_gram996_left_eq : splitChild? row27686Orientation.signs box27686_15_gram996_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram996_left := by decide +kernel

private def box27686_15_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram996_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram996_right : Option (Grid 12) := box27686_15_gram996_rightRows.map Grid.ofRows
private theorem box27686_15_gram996_right_eq : splitChild? row27686Orientation.signs box27686_15_gram996_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram996_right := by decide +kernel

private def box27686_15_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram996_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b3a2b792ba3292a032a09740b7a8b398b375b26575a3b2a392a38793ba83b783a9739873b573a273527353717051503132a09740b7a8b39875a38793ba83b7839873a273907353717051503132a09740b39887a375a38793a9839873a273a073907353717051a3415031403132a0974075a3a273a0739073a471537143717531703132a0))).map Grid.toRows)
private def box27686_15_gram997_run0 : Option (Grid 12) := box27686_15_gram997_run0Rows.map Grid.ofRows
private theorem box27686_15_gram997_run0_eq : (box27686_15_gram996_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b3a2b792ba3292a032a09740b7a8b398b375b26575a3b2a392a38793ba83b783a9739873b573a273527353717051503132a09740b7a8b39875a38793ba83b7839873a273907353717051503132a09740b39887a375a38793a9839873a273a073907353717051a3415031403132a0974075a3a273a0739073a471537143717531703132a0)) = box27686_15_gram997_run0 := by decide +kernel

private def box27686_15_gram997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram997_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b3a2b792ba3292a032a09740b7a8b398b375b26575a3b2a392a38793ba83b783a9739873b573a273527353717051503132a09740b7a8b39875a38793ba83b7839873a273))).map Grid.toRows)
private def box27686_15_gram997_run32 : Option (Grid 12) := box27686_15_gram997_run32Rows.map Grid.ofRows
private theorem box27686_15_gram997_run32_eq : (box27686_15_gram997_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b3a2b792ba3292a032a09740b7a8b398b375b26575a3b2a392a38793ba83b783a9739873b573a273527353717051503132a09740b7a8b39875a38793ba83b7839873a273)) = box27686_15_gram997_run32 := by decide +kernel

private def box27686_15_gram997_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram997_run32.bind (run row27686Orientation.signs 7 0x52b6b2a3b573a2735273b3a2b792))).map Grid.toRows)
private def box27686_15_gram997_run64 : Option (Grid 12) := box27686_15_gram997_run64Rows.map Grid.ofRows
private theorem box27686_15_gram997_run64_eq : (box27686_15_gram997_run32.bind (run row27686Orientation.signs 7 0x52b6b2a3b573a2735273b3a2b792)) = box27686_15_gram997_run64 := by decide +kernel

private theorem box27686_15_gram997_run : box27686_15_gram996_left.bind (run row27686Orientation.signs 71 0x52b6b2a3b573a2735273b3a2b792ba3292a032a09740b7a8b398b375b26575a3b2a392a38793ba83b783a9739873b573a273527353717051503132a09740b7a8b39875a38793ba83b7839873a273907353717051503132a09740b39887a375a38793a9839873a273a073907353717051a3415031403132a0974075a3a273a0739073a471537143717531703132a0) = box27686_15_gram997_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x52b6b2a3b573a2735273b3a2b792ba3292a032a09740b7a8b398b375b26575a3b2a392a38793ba83b783a9739873b573a273527353717051503132a09740b7a8b39875a38793ba83b7839873a273907353717051503132a09740b39887a375a38793a9839873a273a073907353717051a3415031403132a0974075a3a273a0739073a471537143717531703132a0 box27686_15_gram997_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x52b6b2a3b573a2735273b3a2b792ba3292a032a09740b7a8b398b375b26575a3b2a392a38793ba83b783a9739873b573a273527353717051503132a09740b7a8b39875a38793ba83b7839873a273 box27686_15_gram997_run32_eq (box27686_15_gram997_run64_eq))

def box27686_15_gram997 : Tree 12 := .close 71 0x52b6b2a3b573a2735273b3a2b792ba3292a032a09740b7a8b398b375b26575a3b2a392a38793ba83b783a9739873b573a273527353717051503132a09740b7a8b39875a38793ba83b7839873a273907353717051503132a09740b39887a375a38793a9839873a273a073907353717051a3415031403132a0974075a3a273a0739073a471537143717531703132a0
private theorem box27686_15_gram997_checked : box27686_15_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram996_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram997_run (by decide +kernel)

private def box27686_15_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram996_right.bind (run row27686Orientation.signs 32 0x503132a0a9409740a273527360525371a051a3415031403132a0b39843a775a390a39873a273527363725371a34132a0a94043a787a375a3a2735371a341403132709740a47143717031))).map Grid.toRows)
private def box27686_15_gram998_run0 : Option (Grid 12) := box27686_15_gram998_run0Rows.map Grid.ofRows
private theorem box27686_15_gram998_run0_eq : (box27686_15_gram996_right.bind (run row27686Orientation.signs 32 0x503132a0a9409740a273527360525371a051a3415031403132a0b39843a775a390a39873a273527363725371a34132a0a94043a787a375a3a2735371a341403132709740a47143717031)) = box27686_15_gram998_run0 := by decide +kernel

private def box27686_15_gram998_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram998_run0.bind (run row27686Orientation.signs 5 0x503132a0a9409740a273))).map Grid.toRows)
private def box27686_15_gram998_run32 : Option (Grid 12) := box27686_15_gram998_run32Rows.map Grid.ofRows
private theorem box27686_15_gram998_run32_eq : (box27686_15_gram998_run0.bind (run row27686Orientation.signs 5 0x503132a0a9409740a273)) = box27686_15_gram998_run32 := by decide +kernel

private theorem box27686_15_gram998_run : box27686_15_gram996_right.bind (run row27686Orientation.signs 37 0x503132a0a9409740a273527360525371a051a3415031403132a0b39843a775a390a39873a273527363725371a34132a0a94043a787a375a3a2735371a341403132709740a47143717031) = box27686_15_gram998_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x503132a0a9409740a273527360525371a051a3415031403132a0b39843a775a390a39873a273527363725371a34132a0a94043a787a375a3a2735371a341403132709740a47143717031 box27686_15_gram998_run0_eq (box27686_15_gram998_run32_eq)

private def box27686_15_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram998_run32 0 0 1 10 (170904094574763) false).map Grid.toRows)
private def box27686_15_gram998_left : Option (Grid 12) := box27686_15_gram998_leftRows.map Grid.ofRows
private theorem box27686_15_gram998_left_eq : splitChild? row27686Orientation.signs box27686_15_gram998_run32 0 0 1 10 (170904094574763) false = box27686_15_gram998_left := by decide +kernel

private def box27686_15_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram998_run32 0 0 1 10 (170904094574763) true).map Grid.toRows)
private def box27686_15_gram998_right : Option (Grid 12) := box27686_15_gram998_rightRows.map Grid.ofRows
private theorem box27686_15_gram998_right_eq : splitChild? row27686Orientation.signs box27686_15_gram998_run32 0 0 1 10 (170904094574763) true = box27686_15_gram998_right := by decide +kernel

private def box27686_15_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram998_left.bind (run row27686Orientation.signs 32 0x76939753956263527691967197617621632132a09740914096b8529696a561a5a67575a392a390a398739573a27352732173914376a295715371a051a34150314031a621862196a092a032a0a9409740914043a761a5a67587a375a390a381939873a27382732173a653914363525371a341403132a0a9409740914043a787a375a390a3a973a273a471a051a341))).map Grid.toRows)
private def box27686_15_gram999_run0 : Option (Grid 12) := box27686_15_gram999_run0Rows.map Grid.ofRows
private theorem box27686_15_gram999_run0_eq : (box27686_15_gram998_left.bind (run row27686Orientation.signs 32 0x76939753956263527691967197617621632132a09740914096b8529696a561a5a67575a392a390a398739573a27352732173914376a295715371a051a34150314031a621862196a092a032a0a9409740914043a761a5a67587a375a390a381939873a27382732173a653914363525371a341403132a0a9409740914043a787a375a390a3a973a273a471a051a341)) = box27686_15_gram999_run0 := by decide +kernel

private def box27686_15_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram999_run0.bind (run row27686Orientation.signs 32 0x76939753956263527691967197617621632132a09740914096b8529696a561a5a67575a392a390a398739573a27352732173914376a295715371a051a34150314031a621862196a092a032a0a940))).map Grid.toRows)
private def box27686_15_gram999_run32 : Option (Grid 12) := box27686_15_gram999_run32Rows.map Grid.ofRows
private theorem box27686_15_gram999_run32_eq : (box27686_15_gram999_run0.bind (run row27686Orientation.signs 32 0x76939753956263527691967197617621632132a09740914096b8529696a561a5a67575a392a390a398739573a27352732173914376a295715371a051a34150314031a621862196a092a032a0a940)) = box27686_15_gram999_run32 := by decide +kernel

private def box27686_15_gram999_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram999_run32.bind (run row27686Orientation.signs 7 0x7693975395626352769196719761))).map Grid.toRows)
private def box27686_15_gram999_run64 : Option (Grid 12) := box27686_15_gram999_run64Rows.map Grid.ofRows
private theorem box27686_15_gram999_run64_eq : (box27686_15_gram999_run32.bind (run row27686Orientation.signs 7 0x7693975395626352769196719761)) = box27686_15_gram999_run64 := by decide +kernel

private theorem box27686_15_gram999_run : box27686_15_gram998_left.bind (run row27686Orientation.signs 71 0x76939753956263527691967197617621632132a09740914096b8529696a561a5a67575a392a390a398739573a27352732173914376a295715371a051a34150314031a621862196a092a032a0a9409740914043a761a5a67587a375a390a381939873a27382732173a653914363525371a341403132a0a9409740914043a787a375a390a3a973a273a471a051a341) = box27686_15_gram999_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x76939753956263527691967197617621632132a09740914096b8529696a561a5a67575a392a390a398739573a27352732173914376a295715371a051a34150314031a621862196a092a032a0a9409740914043a761a5a67587a375a390a381939873a27382732173a653914363525371a341403132a0a9409740914043a787a375a390a3a973a273a471a051a341 box27686_15_gram999_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x76939753956263527691967197617621632132a09740914096b8529696a561a5a67575a392a390a398739573a27352732173914376a295715371a051a34150314031a621862196a092a032a0a940 box27686_15_gram999_run32_eq (box27686_15_gram999_run64_eq))

def box27686_15_gram999 : Tree 12 := .close 71 0x76939753956263527691967197617621632132a09740914096b8529696a561a5a67575a392a390a398739573a27352732173914376a295715371a051a34150314031a621862196a092a032a0a9409740914043a761a5a67587a375a390a381939873a27382732173a653914363525371a341403132a0a9409740914043a787a375a390a3a973a273a471a051a341
private theorem box27686_15_gram999_checked : box27686_15_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram998_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram999_run (by decide +kernel)

private def box27686_15_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram998_right.bind (run row27686Orientation.signs 32 0xb162b261b2a8b1a8b19861a5a675b26575a352a381a3ba93b1939873b573a27382732173a653914363525371a34132a0b7a8b3a843a775a3ba83b783a973a27387a182a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram1000_run0 : Option (Grid 12) := box27686_15_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1000_run0_eq : (box27686_15_gram998_right.bind (run row27686Orientation.signs 32 0xb162b261b2a8b1a8b19861a5a675b26575a352a381a3ba93b1939873b573a27382732173a653914363525371a34132a0b7a8b3a843a775a3ba83b783a973a27387a182a1a471a051a341)) = box27686_15_gram1000_run0 := by decide +kernel

private def box27686_15_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1000_run0.bind (run row27686Orientation.signs 5 0xb162b261b2a8b1a8b198))).map Grid.toRows)
private def box27686_15_gram1000_run32 : Option (Grid 12) := box27686_15_gram1000_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1000_run32_eq : (box27686_15_gram1000_run0.bind (run row27686Orientation.signs 5 0xb162b261b2a8b1a8b198)) = box27686_15_gram1000_run32 := by decide +kernel

private theorem box27686_15_gram1000_run : box27686_15_gram998_right.bind (run row27686Orientation.signs 37 0xb162b261b2a8b1a8b19861a5a675b26575a352a381a3ba93b1939873b573a27382732173a653914363525371a34132a0b7a8b3a843a775a3ba83b783a973a27387a182a1a471a051a341) = box27686_15_gram1000_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb162b261b2a8b1a8b19861a5a675b26575a352a381a3ba93b1939873b573a27382732173a653914363525371a34132a0b7a8b3a843a775a3ba83b783a973a27387a182a1a471a051a341 box27686_15_gram1000_run0_eq (box27686_15_gram1000_run32_eq)

def box27686_15_gram1000 : Tree 12 := .close 37 0xb162b261b2a8b1a8b19861a5a675b26575a352a381a3ba93b1939873b573a27382732173a653914363525371a34132a0b7a8b3a843a775a3ba83b783a973a27387a182a1a471a051a341
private theorem box27686_15_gram1000_checked : box27686_15_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram998_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1000_run (by decide +kernel)

def box27686_15_gram998 : Tree 12 := .split 37 0x503132a0a9409740a273527360525371a051a3415031403132a0b39843a775a390a39873a273527363725371a34132a0a94043a787a375a3a2735371a341403132709740a47143717031 1 10 (170904094574763) box27686_15_gram999 box27686_15_gram1000
private theorem box27686_15_gram998_checked : box27686_15_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram996_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram998_run box27686_15_gram998_left_eq box27686_15_gram998_right_eq box27686_15_gram999_checked box27686_15_gram1000_checked

def box27686_15_gram996 : Tree 12 := .split 29 0x9740a051a3415031403143a787a3a273a34132a0984043a775a38493a273807384715371a051a341403132a084a743a787a375a3a27350737031 1 7 (-102650048262245) box27686_15_gram997 box27686_15_gram998
private theorem box27686_15_gram996_checked : box27686_15_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram990_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram996_run box27686_15_gram996_left_eq box27686_15_gram996_right_eq box27686_15_gram997_checked box27686_15_gram998_checked

def box27686_15_gram990 : Tree 12 := .split 11 0x43a798a397a3a341a94043a7a341403143a7a471a051 3 7 (27468391284405) box27686_15_gram991 box27686_15_gram996
private theorem box27686_15_gram990_checked : box27686_15_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram989_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram990_run box27686_15_gram990_left_eq box27686_15_gram990_right_eq box27686_15_gram991_checked box27686_15_gram996_checked

private def box27686_15_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram989_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_15_gram1001_run0 : Option (Grid 12) := box27686_15_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1001_run0_eq : (box27686_15_gram989_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_15_gram1001_run0 := by decide +kernel

private theorem box27686_15_gram1001_run : box27686_15_gram989_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_15_gram1001_run0 :=
  box27686_15_gram1001_run0_eq

def box27686_15_gram1001 : Tree 12 := .close 1 0xa031
private theorem box27686_15_gram1001_checked : box27686_15_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram989_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1001_run (by decide +kernel)

def box27686_15_gram989 : Tree 12 := .split 10 0xa03192309541a341a93132705073547143717031 1 10 (181328517480764) box27686_15_gram990 box27686_15_gram1001
theorem box27686_15_gram989_checked : box27686_15_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram988_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram989_run box27686_15_gram989_left_eq box27686_15_gram989_right_eq box27686_15_gram990_checked box27686_15_gram1001_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
