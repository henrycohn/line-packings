module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1148_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_16_gram1158_run0 : Option (Grid 12) := box27686_16_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1158_run0_eq : (box27686_16_gram1148_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_16_gram1158_run0 := by decide +kernel

private theorem box27686_16_gram1158_run : box27686_16_gram1148_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_16_gram1158_run0 :=
  box27686_16_gram1158_run0_eq

private def box27686_16_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1158_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1158_left : Option (Grid 12) := box27686_16_gram1158_leftRows.map Grid.ofRows
private theorem box27686_16_gram1158_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1158_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram1158_left := by decide +kernel

private def box27686_16_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1158_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1158_right : Option (Grid 12) := box27686_16_gram1158_rightRows.map Grid.ofRows
private theorem box27686_16_gram1158_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1158_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram1158_right := by decide +kernel

private def box27686_16_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1158_left.bind (run row27686Orientation.signs 11 0x6372503121735371403132705073a07275a143717031))).map Grid.toRows)
private def box27686_16_gram1159_run0 : Option (Grid 12) := box27686_16_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1159_run0_eq : (box27686_16_gram1158_left.bind (run row27686Orientation.signs 11 0x6372503121735371403132705073a07275a143717031)) = box27686_16_gram1159_run0 := by decide +kernel

private theorem box27686_16_gram1159_run : box27686_16_gram1158_left.bind (run row27686Orientation.signs 11 0x6372503121735371403132705073a07275a143717031) = box27686_16_gram1159_run0 :=
  box27686_16_gram1159_run0_eq

private def box27686_16_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1159_run0 0 0 1 10 (149014207477130) false).map Grid.toRows)
private def box27686_16_gram1159_left : Option (Grid 12) := box27686_16_gram1159_leftRows.map Grid.ofRows
private theorem box27686_16_gram1159_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1159_run0 0 0 1 10 (149014207477130) false = box27686_16_gram1159_left := by decide +kernel

private def box27686_16_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1159_run0 0 0 1 10 (149014207477130) true).map Grid.toRows)
private def box27686_16_gram1159_right : Option (Grid 12) := box27686_16_gram1159_rightRows.map Grid.ofRows
private theorem box27686_16_gram1159_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1159_run0 0 0 1 10 (149014207477130) true = box27686_16_gram1159_right := by decide +kernel

private def box27686_16_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1159_left.bind (run row27686Orientation.signs 32 0x86b9967182618621762186b961a59671a62161a5a6216175762161a5a62161a5a05197415031a6219840914061a5849382738073a653765391439043635253714031984084a743a787a3a2735273807387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1160_run0 : Option (Grid 12) := box27686_16_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1160_run0_eq : (box27686_16_gram1159_left.bind (run row27686Orientation.signs 32 0x86b9967182618621762186b961a59671a62161a5a6216175762161a5a62161a5a05197415031a6219840914061a5849382738073a653765391439043635253714031984084a743a787a3a2735273807387a175a1a471a371)) = box27686_16_gram1160_run0 := by decide +kernel

private def box27686_16_gram1160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1160_run0.bind (run row27686Orientation.signs 12 0x86b9967182618621762186b961a59671a62161a5a6216175))).map Grid.toRows)
private def box27686_16_gram1160_run32 : Option (Grid 12) := box27686_16_gram1160_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1160_run32_eq : (box27686_16_gram1160_run0.bind (run row27686Orientation.signs 12 0x86b9967182618621762186b961a59671a62161a5a6216175)) = box27686_16_gram1160_run32 := by decide +kernel

private theorem box27686_16_gram1160_run : box27686_16_gram1159_left.bind (run row27686Orientation.signs 44 0x86b9967182618621762186b961a59671a62161a5a6216175762161a5a62161a5a05197415031a6219840914061a5849382738073a653765391439043635253714031984084a743a787a3a2735273807387a175a1a471a371) = box27686_16_gram1160_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b9967182618621762186b961a59671a62161a5a6216175762161a5a62161a5a05197415031a6219840914061a5849382738073a653765391439043635253714031984084a743a787a3a2735273807387a175a1a471a371 box27686_16_gram1160_run0_eq (box27686_16_gram1160_run32_eq)

private def box27686_16_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1160_run32 0 0 3 7 (57709798951857) false).map Grid.toRows)
private def box27686_16_gram1160_left : Option (Grid 12) := box27686_16_gram1160_leftRows.map Grid.ofRows
private theorem box27686_16_gram1160_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1160_run32 0 0 3 7 (57709798951857) false = box27686_16_gram1160_left := by decide +kernel

private def box27686_16_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1160_run32 0 0 3 7 (57709798951857) true).map Grid.toRows)
private def box27686_16_gram1160_right : Option (Grid 12) := box27686_16_gram1160_rightRows.map Grid.ofRows
private theorem box27686_16_gram1160_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1160_run32 0 0 3 7 (57709798951857) true = box27686_16_gram1160_right := by decide +kernel

private def box27686_16_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1160_left.bind (run row27686Orientation.signs 30 0x86b996b898b6987396718621762182a09840974086b984a798b661a587a380a3a273217391439043a0729671a3714371826197317031a62186213270))).map Grid.toRows)
private def box27686_16_gram1161_run0 : Option (Grid 12) := box27686_16_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1161_run0_eq : (box27686_16_gram1160_left.bind (run row27686Orientation.signs 30 0x86b996b898b6987396718621762182a09840974086b984a798b661a587a380a3a273217391439043a0729671a3714371826197317031a62186213270)) = box27686_16_gram1161_run0 := by decide +kernel

private theorem box27686_16_gram1161_run : box27686_16_gram1160_left.bind (run row27686Orientation.signs 30 0x86b996b898b6987396718621762182a09840974086b984a798b661a587a380a3a273217391439043a0729671a3714371826197317031a62186213270) = box27686_16_gram1161_run0 :=
  box27686_16_gram1161_run0_eq

def box27686_16_gram1161 : Tree 12 := .close 30 0x86b996b898b6987396718621762182a09840974086b984a798b661a587a380a3a273217391439043a0729671a3714371826197317031a62186213270
private theorem box27686_16_gram1161_checked : box27686_16_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1160_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1161_run (by decide +kernel)

private def box27686_16_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1160_right.bind (run row27686Orientation.signs 23 0x862186b996b898b661a5819398738273a62186219840974086b984a787a380a3827321739671a371826197317031))).map Grid.toRows)
private def box27686_16_gram1162_run0 : Option (Grid 12) := box27686_16_gram1162_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1162_run0_eq : (box27686_16_gram1160_right.bind (run row27686Orientation.signs 23 0x862186b996b898b661a5819398738273a62186219840974086b984a787a380a3827321739671a371826197317031)) = box27686_16_gram1162_run0 := by decide +kernel

private theorem box27686_16_gram1162_run : box27686_16_gram1160_right.bind (run row27686Orientation.signs 23 0x862186b996b898b661a5819398738273a62186219840974086b984a787a380a3827321739671a371826197317031) = box27686_16_gram1162_run0 :=
  box27686_16_gram1162_run0_eq

def box27686_16_gram1162 : Tree 12 := .close 23 0x862186b996b898b661a5819398738273a62186219840974086b984a787a380a3827321739671a371826197317031
private theorem box27686_16_gram1162_checked : box27686_16_gram1162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1160_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1162_run (by decide +kernel)

def box27686_16_gram1160 : Tree 12 := .split 44 0x86b9967182618621762186b961a59671a62161a5a6216175762161a5a62161a5a05197415031a6219840914061a5849382738073a653765391439043635253714031984084a743a787a3a2735273807387a175a1a471a371 3 7 (57709798951857) box27686_16_gram1161 box27686_16_gram1162
private theorem box27686_16_gram1160_checked : box27686_16_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1159_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1160_run box27686_16_gram1160_left_eq box27686_16_gram1160_right_eq box27686_16_gram1161_checked box27686_16_gram1162_checked

private def box27686_16_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1159_right.bind (run row27686Orientation.signs 32 0x917661a596759765a165716561949764916497a396a36493a673a6537653a3829562763296719571647163718261643186b963b996b8b39898b661a595629671a6218621762192a098409740914086b921a798b661a590a3a27382735273217382a196719741a6218621762132a0a94098409740914021a764a561a590a380a3a2738273217382a1a05197415031a62132a0a94021a761a590a3a27321738073a6537653914363525371403132a0a94084a743a7a67587a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_16_gram1163_run0 : Option (Grid 12) := box27686_16_gram1163_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1163_run0_eq : (box27686_16_gram1159_right.bind (run row27686Orientation.signs 32 0x917661a596759765a165716561949764916497a396a36493a673a6537653a3829562763296719571647163718261643186b963b996b8b39898b661a595629671a6218621762192a098409740914086b921a798b661a590a3a27382735273217382a196719741a6218621762132a0a94098409740914021a764a561a590a380a3a2738273217382a1a05197415031a62132a0a94021a761a590a3a27321738073a6537653914363525371403132a0a94084a743a7a67587a3a273527387a175a1a471a371a051)) = box27686_16_gram1163_run0 := by decide +kernel

private def box27686_16_gram1163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1163_run0.bind (run row27686Orientation.signs 32 0x917661a596759765a165716561949764916497a396a36493a673a6537653a3829562763296719571647163718261643186b963b996b8b39898b661a595629671a6218621762192a098409740914086b921a798b661a590a3a27382735273217382a196719741a6218621762132a0a94098409740914021a764a561a590a380a3a27382732173))).map Grid.toRows)
private def box27686_16_gram1163_run32 : Option (Grid 12) := box27686_16_gram1163_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1163_run32_eq : (box27686_16_gram1163_run0.bind (run row27686Orientation.signs 32 0x917661a596759765a165716561949764916497a396a36493a673a6537653a3829562763296719571647163718261643186b963b996b8b39898b661a595629671a6218621762192a098409740914086b921a798b661a590a3a27382735273217382a196719741a6218621762132a0a94098409740914021a764a561a590a380a3a27382732173)) = box27686_16_gram1163_run32 := by decide +kernel

private def box27686_16_gram1163_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1163_run32.bind (run row27686Orientation.signs 32 0x917661a596759765a165716561949764916497a396a36493a673a6537653a3829562763296719571647163718261643186b963b996b8b39898b661a595629671a62186217621))).map Grid.toRows)
private def box27686_16_gram1163_run64 : Option (Grid 12) := box27686_16_gram1163_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1163_run64_eq : (box27686_16_gram1163_run32.bind (run row27686Orientation.signs 32 0x917661a596759765a165716561949764916497a396a36493a673a6537653a3829562763296719571647163718261643186b963b996b8b39898b661a595629671a62186217621)) = box27686_16_gram1163_run64 := by decide +kernel

private def box27686_16_gram1163_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1163_run64.bind (run row27686Orientation.signs 3 0x917661a59675))).map Grid.toRows)
private def box27686_16_gram1163_run96 : Option (Grid 12) := box27686_16_gram1163_run96Rows.map Grid.ofRows
private theorem box27686_16_gram1163_run96_eq : (box27686_16_gram1163_run64.bind (run row27686Orientation.signs 3 0x917661a59675)) = box27686_16_gram1163_run96 := by decide +kernel

private theorem box27686_16_gram1163_run : box27686_16_gram1159_right.bind (run row27686Orientation.signs 99 0x917661a596759765a165716561949764916497a396a36493a673a6537653a3829562763296719571647163718261643186b963b996b8b39898b661a595629671a6218621762192a098409740914086b921a798b661a590a3a27382735273217382a196719741a6218621762132a0a94098409740914021a764a561a590a380a3a2738273217382a1a05197415031a62132a0a94021a761a590a3a27321738073a6537653914363525371403132a0a94084a743a7a67587a3a273527387a175a1a471a371a051) = box27686_16_gram1163_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x917661a596759765a165716561949764916497a396a36493a673a6537653a3829562763296719571647163718261643186b963b996b8b39898b661a595629671a6218621762192a098409740914086b921a798b661a590a3a27382735273217382a196719741a6218621762132a0a94098409740914021a764a561a590a380a3a2738273217382a1a05197415031a62132a0a94021a761a590a3a27321738073a6537653914363525371403132a0a94084a743a7a67587a3a273527387a175a1a471a371a051 box27686_16_gram1163_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x917661a596759765a165716561949764916497a396a36493a673a6537653a3829562763296719571647163718261643186b963b996b8b39898b661a595629671a6218621762192a098409740914086b921a798b661a590a3a27382735273217382a196719741a6218621762132a0a94098409740914021a764a561a590a380a3a27382732173 box27686_16_gram1163_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x917661a596759765a165716561949764916497a396a36493a673a6537653a3829562763296719571647163718261643186b963b996b8b39898b661a595629671a62186217621 box27686_16_gram1163_run64_eq (box27686_16_gram1163_run96_eq)))

def box27686_16_gram1163 : Tree 12 := .close 99 0x917661a596759765a165716561949764916497a396a36493a673a6537653a3829562763296719571647163718261643186b963b996b8b39898b661a595629671a6218621762192a098409740914086b921a798b661a590a3a27382735273217382a196719741a6218621762132a0a94098409740914021a764a561a590a380a3a2738273217382a1a05197415031a62132a0a94021a761a590a3a27321738073a6537653914363525371403132a0a94084a743a7a67587a3a273527387a175a1a471a371a051
private theorem box27686_16_gram1163_checked : box27686_16_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1159_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1163_run (by decide +kernel)

def box27686_16_gram1159 : Tree 12 := .split 11 0x6372503121735371403132705073a07275a143717031 1 10 (149014207477130) box27686_16_gram1160 box27686_16_gram1163
private theorem box27686_16_gram1159_checked : box27686_16_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1158_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1159_run box27686_16_gram1159_left_eq box27686_16_gram1159_right_eq box27686_16_gram1160_checked box27686_16_gram1163_checked

private def box27686_16_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1158_right.bind (run row27686Orientation.signs 26 0x762161a52173a62132a061a5a2732173a6537653635232a0a2735273a07363725031403132709143a07275a1a371537143717031))).map Grid.toRows)
private def box27686_16_gram1164_run0 : Option (Grid 12) := box27686_16_gram1164_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1164_run0_eq : (box27686_16_gram1158_right.bind (run row27686Orientation.signs 26 0x762161a52173a62132a061a5a2732173a6537653635232a0a2735273a07363725031403132709143a07275a1a371537143717031)) = box27686_16_gram1164_run0 := by decide +kernel

private theorem box27686_16_gram1164_run : box27686_16_gram1158_right.bind (run row27686Orientation.signs 26 0x762161a52173a62132a061a5a2732173a6537653635232a0a2735273a07363725031403132709143a07275a1a371537143717031) = box27686_16_gram1164_run0 :=
  box27686_16_gram1164_run0_eq

private def box27686_16_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1164_run0 0 0 1 10 (149014207477130) false).map Grid.toRows)
private def box27686_16_gram1164_left : Option (Grid 12) := box27686_16_gram1164_leftRows.map Grid.ofRows
private theorem box27686_16_gram1164_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1164_run0 0 0 1 10 (149014207477130) false = box27686_16_gram1164_left := by decide +kernel

private def box27686_16_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1164_run0 0 0 1 10 (149014207477130) true).map Grid.toRows)
private def box27686_16_gram1164_right : Option (Grid 12) := box27686_16_gram1164_rightRows.map Grid.ofRows
private theorem box27686_16_gram1164_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1164_run0 0 0 1 10 (149014207477130) true = box27686_16_gram1164_right := by decide +kernel

private def box27686_16_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1164_left.bind (run row27686Orientation.signs 32 0x32a0a9406175826186217621617590a3a27382732173762132a0a94090a3a2732173a051503132a0a940a273a07353717051403132a043a7617587a3a273507387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1165_run0 : Option (Grid 12) := box27686_16_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1165_run0_eq : (box27686_16_gram1164_left.bind (run row27686Orientation.signs 32 0x32a0a9406175826186217621617590a3a27382732173762132a0a94090a3a2732173a051503132a0a940a273a07353717051403132a043a7617587a3a273507387a175a1a471a371)) = box27686_16_gram1165_run0 := by decide +kernel

private def box27686_16_gram1165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1165_run0.bind (run row27686Orientation.signs 4 0x32a0a94061758261))).map Grid.toRows)
private def box27686_16_gram1165_run32 : Option (Grid 12) := box27686_16_gram1165_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1165_run32_eq : (box27686_16_gram1165_run0.bind (run row27686Orientation.signs 4 0x32a0a94061758261)) = box27686_16_gram1165_run32 := by decide +kernel

private theorem box27686_16_gram1165_run : box27686_16_gram1164_left.bind (run row27686Orientation.signs 36 0x32a0a9406175826186217621617590a3a27382732173762132a0a94090a3a2732173a051503132a0a940a273a07353717051403132a043a7617587a3a273507387a175a1a471a371) = box27686_16_gram1165_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x32a0a9406175826186217621617590a3a27382732173762132a0a94090a3a2732173a051503132a0a940a273a07353717051403132a043a7617587a3a273507387a175a1a471a371 box27686_16_gram1165_run0_eq (box27686_16_gram1165_run32_eq)

private def box27686_16_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1165_run32 0 0 3 7 (57709798951857) false).map Grid.toRows)
private def box27686_16_gram1165_left : Option (Grid 12) := box27686_16_gram1165_leftRows.map Grid.ofRows
private theorem box27686_16_gram1165_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1165_run32 0 0 3 7 (57709798951857) false = box27686_16_gram1165_left := by decide +kernel

private def box27686_16_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1165_run32 0 0 3 7 (57709798951857) true).map Grid.toRows)
private def box27686_16_gram1165_right : Option (Grid 12) := box27686_16_gram1165_rightRows.map Grid.ofRows
private theorem box27686_16_gram1165_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1165_run32 0 0 3 7 (57709798951857) true = box27686_16_gram1165_right := by decide +kernel

private def box27686_16_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1165_left.bind (run row27686Orientation.signs 32 0x8197918798b697a387a3a983817398a2a38287329671826197318621762132a0a940914086b998b661a592a390a3a273827381732173914396718261a051973150314031a6218621762192a032a0a9409840914084a743a787a390a380a3a2738273217380739143a072a371537143717031))).map Grid.toRows)
private def box27686_16_gram1166_run0 : Option (Grid 12) := box27686_16_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1166_run0_eq : (box27686_16_gram1165_left.bind (run row27686Orientation.signs 32 0x8197918798b697a387a3a983817398a2a38287329671826197318621762132a0a940914086b998b661a592a390a3a273827381732173914396718261a051973150314031a6218621762192a032a0a9409840914084a743a787a390a380a3a2738273217380739143a072a371537143717031)) = box27686_16_gram1166_run0 := by decide +kernel

private def box27686_16_gram1166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1166_run0.bind (run row27686Orientation.signs 25 0x8197918798b697a387a3a983817398a2a38287329671826197318621762132a0a940914086b998b661a592a390a3a2738273))).map Grid.toRows)
private def box27686_16_gram1166_run32 : Option (Grid 12) := box27686_16_gram1166_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1166_run32_eq : (box27686_16_gram1166_run0.bind (run row27686Orientation.signs 25 0x8197918798b697a387a3a983817398a2a38287329671826197318621762132a0a940914086b998b661a592a390a3a2738273)) = box27686_16_gram1166_run32 := by decide +kernel

private theorem box27686_16_gram1166_run : box27686_16_gram1165_left.bind (run row27686Orientation.signs 57 0x8197918798b697a387a3a983817398a2a38287329671826197318621762132a0a940914086b998b661a592a390a3a273827381732173914396718261a051973150314031a6218621762192a032a0a9409840914084a743a787a390a380a3a2738273217380739143a072a371537143717031) = box27686_16_gram1166_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x8197918798b697a387a3a983817398a2a38287329671826197318621762132a0a940914086b998b661a592a390a3a273827381732173914396718261a051973150314031a6218621762192a032a0a9409840914084a743a787a390a380a3a2738273217380739143a072a371537143717031 box27686_16_gram1166_run0_eq (box27686_16_gram1166_run32_eq)

def box27686_16_gram1166 : Tree 12 := .close 57 0x8197918798b697a387a3a983817398a2a38287329671826197318621762132a0a940914086b998b661a592a390a3a273827381732173914396718261a051973150314031a6218621762192a032a0a9409840914084a743a787a390a380a3a2738273217380739143a072a371537143717031
private theorem box27686_16_gram1166_checked : box27686_16_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1165_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1166_run (by decide +kernel)

private def box27686_16_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1165_right.bind (run row27686Orientation.signs 26 0x81628132826186b996b898b661758273817321739671867197419731762132a0984084a787a390a380a3217380739143a3714371))).map Grid.toRows)
private def box27686_16_gram1167_run0 : Option (Grid 12) := box27686_16_gram1167_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1167_run0_eq : (box27686_16_gram1165_right.bind (run row27686Orientation.signs 26 0x81628132826186b996b898b661758273817321739671867197419731762132a0984084a787a390a380a3217380739143a3714371)) = box27686_16_gram1167_run0 := by decide +kernel

private theorem box27686_16_gram1167_run : box27686_16_gram1165_right.bind (run row27686Orientation.signs 26 0x81628132826186b996b898b661758273817321739671867197419731762132a0984084a787a390a380a3217380739143a3714371) = box27686_16_gram1167_run0 :=
  box27686_16_gram1167_run0_eq

def box27686_16_gram1167 : Tree 12 := .close 26 0x81628132826186b996b898b661758273817321739671867197419731762132a0984084a787a390a380a3217380739143a3714371
private theorem box27686_16_gram1167_checked : box27686_16_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1165_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1167_run (by decide +kernel)

def box27686_16_gram1165 : Tree 12 := .split 36 0x32a0a9406175826186217621617590a3a27382732173762132a0a94090a3a2732173a051503132a0a940a273a07353717051403132a043a7617587a3a273507387a175a1a471a371 3 7 (57709798951857) box27686_16_gram1166 box27686_16_gram1167
private theorem box27686_16_gram1165_checked : box27686_16_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1164_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1165_run box27686_16_gram1165_left_eq box27686_16_gram1165_right_eq box27686_16_gram1166_checked box27686_16_gram1167_checked

private def box27686_16_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1164_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a380a3a27382732173a37282a19671a05197315031a6218621762132a0a9409840914084a721a761a587a390a3a27382732173a0738073a37282a153717051a62132a0a94021a7617587a3a273a073507387a175a180a1a471a371))).map Grid.toRows)
private def box27686_16_gram1168_run0 : Option (Grid 12) := box27686_16_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1168_run0_eq : (box27686_16_gram1164_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a380a3a27382732173a37282a19671a05197315031a6218621762132a0a9409840914084a721a761a587a390a3a27382732173a0738073a37282a153717051a62132a0a94021a7617587a3a273a073507387a175a180a1a471a371)) = box27686_16_gram1168_run0 := by decide +kernel

private def box27686_16_gram1168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1168_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a380a3a27382732173a37282a19671a05197315031a62186217621))).map Grid.toRows)
private def box27686_16_gram1168_run32 : Option (Grid 12) := box27686_16_gram1168_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1168_run32_eq : (box27686_16_gram1168_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a380a3a27382732173a37282a19671a05197315031a62186217621)) = box27686_16_gram1168_run32 := by decide +kernel

private def box27686_16_gram1168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1168_run32.bind (run row27686Orientation.signs 4 0x6431649063b996b8))).map Grid.toRows)
private def box27686_16_gram1168_run64 : Option (Grid 12) := box27686_16_gram1168_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1168_run64_eq : (box27686_16_gram1168_run32.bind (run row27686Orientation.signs 4 0x6431649063b996b8)) = box27686_16_gram1168_run64 := by decide +kernel

private theorem box27686_16_gram1168_run : box27686_16_gram1164_right.bind (run row27686Orientation.signs 68 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a380a3a27382732173a37282a19671a05197315031a6218621762132a0a9409840914084a721a761a587a390a3a27382732173a0738073a37282a153717051a62132a0a94021a7617587a3a273a073507387a175a180a1a471a371) = box27686_16_gram1168_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a380a3a27382732173a37282a19671a05197315031a6218621762132a0a9409840914084a721a761a587a390a3a27382732173a0738073a37282a153717051a62132a0a94021a7617587a3a273a073507387a175a180a1a471a371 box27686_16_gram1168_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a380a3a27382732173a37282a19671a05197315031a62186217621 box27686_16_gram1168_run32_eq (box27686_16_gram1168_run64_eq))

def box27686_16_gram1168 : Tree 12 := .close 68 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a380a3a27382732173a37282a19671a05197315031a6218621762132a0a9409840914084a721a761a587a390a3a27382732173a0738073a37282a153717051a62132a0a94021a7617587a3a273a073507387a175a180a1a471a371
private theorem box27686_16_gram1168_checked : box27686_16_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1164_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1168_run (by decide +kernel)

def box27686_16_gram1164 : Tree 12 := .split 26 0x762161a52173a62132a061a5a2732173a6537653635232a0a2735273a07363725031403132709143a07275a1a371537143717031 1 10 (149014207477130) box27686_16_gram1165 box27686_16_gram1168
private theorem box27686_16_gram1164_checked : box27686_16_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1158_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1164_run box27686_16_gram1164_left_eq box27686_16_gram1164_right_eq box27686_16_gram1165_checked box27686_16_gram1168_checked

def box27686_16_gram1158 : Tree 12 := .split 2 0x43a7a371 1 7 (-56861732013596) box27686_16_gram1159 box27686_16_gram1164
theorem box27686_16_gram1158_checked : box27686_16_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1148_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1158_run box27686_16_gram1158_left_eq box27686_16_gram1158_right_eq box27686_16_gram1159_checked box27686_16_gram1164_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
