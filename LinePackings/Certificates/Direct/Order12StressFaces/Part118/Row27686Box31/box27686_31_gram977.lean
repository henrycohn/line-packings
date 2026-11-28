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
private def box27686_31_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram965_right.bind (run row27686Orientation.signs 4 0x5371327075a17031))).map Grid.toRows)
private def box27686_31_gram977_run0 : Option (Grid 12) := box27686_31_gram977_run0Rows.map Grid.ofRows
private theorem box27686_31_gram977_run0_eq : (box27686_31_gram965_right.bind (run row27686Orientation.signs 4 0x5371327075a17031)) = box27686_31_gram977_run0 := by decide +kernel

private theorem box27686_31_gram977_run : box27686_31_gram965_right.bind (run row27686Orientation.signs 4 0x5371327075a17031) = box27686_31_gram977_run0 :=
  box27686_31_gram977_run0_eq

private def box27686_31_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram977_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram977_left : Option (Grid 12) := box27686_31_gram977_leftRows.map Grid.ofRows
private theorem box27686_31_gram977_left_eq : splitChild? row27686Orientation.signs box27686_31_gram977_run0 0 0 1 10 (130764448847996) false = box27686_31_gram977_left := by decide +kernel

private def box27686_31_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram977_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram977_right : Option (Grid 12) := box27686_31_gram977_rightRows.map Grid.ofRows
private theorem box27686_31_gram977_right_eq : splitChild? row27686Orientation.signs box27686_31_gram977_run0 0 0 1 10 (130764448847996) true = box27686_31_gram977_right := by decide +kernel

private def box27686_31_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram977_left.bind (run row27686Orientation.signs 8 0x632060525371a6755273507375a1a471))).map Grid.toRows)
private def box27686_31_gram978_run0 : Option (Grid 12) := box27686_31_gram978_run0Rows.map Grid.ofRows
private theorem box27686_31_gram978_run0_eq : (box27686_31_gram977_left.bind (run row27686Orientation.signs 8 0x632060525371a6755273507375a1a471)) = box27686_31_gram978_run0 := by decide +kernel

private theorem box27686_31_gram978_run : box27686_31_gram977_left.bind (run row27686Orientation.signs 8 0x632060525371a6755273507375a1a471) = box27686_31_gram978_run0 :=
  box27686_31_gram978_run0_eq

private def box27686_31_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram978_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram978_left : Option (Grid 12) := box27686_31_gram978_leftRows.map Grid.ofRows
private theorem box27686_31_gram978_left_eq : splitChild? row27686Orientation.signs box27686_31_gram978_run0 0 0 3 7 (4662040155617) false = box27686_31_gram978_left := by decide +kernel

private def box27686_31_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram978_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram978_right : Option (Grid 12) := box27686_31_gram978_rightRows.map Grid.ofRows
private theorem box27686_31_gram978_right_eq : splitChild? row27686Orientation.signs box27686_31_gram978_run0 0 0 3 7 (4662040155617) true = box27686_31_gram978_right := by decide +kernel

private def box27686_31_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram978_left.bind (run row27686Orientation.signs 32 0x9840a675817380737653763287a18471a94061a590a38493a9838173a653635287a1a940984052738173807384714031327084a787a3a0739143a371537143717031))).map Grid.toRows)
private def box27686_31_gram979_run0 : Option (Grid 12) := box27686_31_gram979_run0Rows.map Grid.ofRows
private theorem box27686_31_gram979_run0_eq : (box27686_31_gram978_left.bind (run row27686Orientation.signs 32 0x9840a675817380737653763287a18471a94061a590a38493a9838173a653635287a1a940984052738173807384714031327084a787a3a0739143a371537143717031)) = box27686_31_gram979_run0 := by decide +kernel

private def box27686_31_gram979_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram979_run0.bind (run row27686Orientation.signs 1 0x9840))).map Grid.toRows)
private def box27686_31_gram979_run32 : Option (Grid 12) := box27686_31_gram979_run32Rows.map Grid.ofRows
private theorem box27686_31_gram979_run32_eq : (box27686_31_gram979_run0.bind (run row27686Orientation.signs 1 0x9840)) = box27686_31_gram979_run32 := by decide +kernel

private theorem box27686_31_gram979_run : box27686_31_gram978_left.bind (run row27686Orientation.signs 33 0x9840a675817380737653763287a18471a94061a590a38493a9838173a653635287a1a940984052738173807384714031327084a787a3a0739143a371537143717031) = box27686_31_gram979_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x9840a675817380737653763287a18471a94061a590a38493a9838173a653635287a1a940984052738173807384714031327084a787a3a0739143a371537143717031 box27686_31_gram979_run0_eq (box27686_31_gram979_run32_eq)

private def box27686_31_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram979_run32 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram979_left : Option (Grid 12) := box27686_31_gram979_leftRows.map Grid.ofRows
private theorem box27686_31_gram979_left_eq : splitChild? row27686Orientation.signs box27686_31_gram979_run32 0 0 1 7 (-80846566055899) false = box27686_31_gram979_left := by decide +kernel

private def box27686_31_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram979_run32 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram979_right : Option (Grid 12) := box27686_31_gram979_rightRows.map Grid.ofRows
private theorem box27686_31_gram979_right_eq : splitChild? row27686Orientation.signs box27686_31_gram979_run32 0 0 1 7 (-80846566055899) true = box27686_31_gram979_right := by decide +kernel

private def box27686_31_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram979_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a67598a396a39873a6536352763286213270a940974086b961a5a67587a396a382a3a9839873a2738273527381732173a073a65375a19671a471a3716371537197317031))).map Grid.toRows)
private def box27686_31_gram980_run0 : Option (Grid 12) := box27686_31_gram980_run0Rows.map Grid.ofRows
private theorem box27686_31_gram980_run0_eq : (box27686_31_gram979_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a67598a396a39873a6536352763286213270a940974086b961a5a67587a396a382a3a9839873a2738273527381732173a073a65375a19671a471a3716371537197317031)) = box27686_31_gram980_run0 := by decide +kernel

private def box27686_31_gram980_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram980_run0.bind (run row27686Orientation.signs 5 0x63a996b898b6a67598a3))).map Grid.toRows)
private def box27686_31_gram980_run32 : Option (Grid 12) := box27686_31_gram980_run32Rows.map Grid.ofRows
private theorem box27686_31_gram980_run32_eq : (box27686_31_gram980_run0.bind (run row27686Orientation.signs 5 0x63a996b898b6a67598a3)) = box27686_31_gram980_run32 := by decide +kernel

private theorem box27686_31_gram980_run : box27686_31_gram979_left.bind (run row27686Orientation.signs 37 0x63a996b898b6a67598a396a39873a6536352763286213270a940974086b961a5a67587a396a382a3a9839873a2738273527381732173a073a65375a19671a471a3716371537197317031) = box27686_31_gram980_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63a996b898b6a67598a396a39873a6536352763286213270a940974086b961a5a67587a396a382a3a9839873a2738273527381732173a073a65375a19671a471a3716371537197317031 box27686_31_gram980_run0_eq (box27686_31_gram980_run32_eq)

def box27686_31_gram980 : Tree 12 := .close 37 0x63a996b898b6a67598a396a39873a6536352763286213270a940974086b961a5a67587a396a382a3a9839873a2738273527381732173a073a65375a19671a471a3716371537197317031
private theorem box27686_31_gram980_checked : box27686_31_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram979_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram980_run (by decide +kernel)

private def box27686_31_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram979_right.bind (run row27686Orientation.signs 32 0x64a0a69064906480a940961086b961a960a996b898b664a561a5a67596a375a398738073a653635260527632537197315031403186213270a94086b961a5a67587a396a382a390a3a983a2738273527381732173a073a6539143635287a175a19671a471a37163715371437197317031))).map Grid.toRows)
private def box27686_31_gram981_run0 : Option (Grid 12) := box27686_31_gram981_run0Rows.map Grid.ofRows
private theorem box27686_31_gram981_run0_eq : (box27686_31_gram979_right.bind (run row27686Orientation.signs 32 0x64a0a69064906480a940961086b961a960a996b898b664a561a5a67596a375a398738073a653635260527632537197315031403186213270a94086b961a5a67587a396a382a390a3a983a2738273527381732173a073a6539143635287a175a19671a471a37163715371437197317031)) = box27686_31_gram981_run0 := by decide +kernel

private def box27686_31_gram981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram981_run0.bind (run row27686Orientation.signs 24 0x64a0a69064906480a940961086b961a960a996b898b664a561a5a67596a375a398738073a65363526052763253719731))).map Grid.toRows)
private def box27686_31_gram981_run32 : Option (Grid 12) := box27686_31_gram981_run32Rows.map Grid.ofRows
private theorem box27686_31_gram981_run32_eq : (box27686_31_gram981_run0.bind (run row27686Orientation.signs 24 0x64a0a69064906480a940961086b961a960a996b898b664a561a5a67596a375a398738073a65363526052763253719731)) = box27686_31_gram981_run32 := by decide +kernel

private theorem box27686_31_gram981_run : box27686_31_gram979_right.bind (run row27686Orientation.signs 56 0x64a0a69064906480a940961086b961a960a996b898b664a561a5a67596a375a398738073a653635260527632537197315031403186213270a94086b961a5a67587a396a382a390a3a983a2738273527381732173a073a6539143635287a175a19671a471a37163715371437197317031) = box27686_31_gram981_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x64a0a69064906480a940961086b961a960a996b898b664a561a5a67596a375a398738073a653635260527632537197315031403186213270a94086b961a5a67587a396a382a390a3a983a2738273527381732173a073a6539143635287a175a19671a471a37163715371437197317031 box27686_31_gram981_run0_eq (box27686_31_gram981_run32_eq)

def box27686_31_gram981 : Tree 12 := .close 56 0x64a0a69064906480a940961086b961a960a996b898b664a561a5a67596a375a398738073a653635260527632537197315031403186213270a94086b961a5a67587a396a382a390a3a983a2738273527381732173a073a6539143635287a175a19671a471a37163715371437197317031
private theorem box27686_31_gram981_checked : box27686_31_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram979_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram981_run (by decide +kernel)

def box27686_31_gram979 : Tree 12 := .split 33 0x9840a675817380737653763287a18471a94061a590a38493a9838173a653635287a1a940984052738173807384714031327084a787a3a0739143a371537143717031 1 7 (-80846566055899) box27686_31_gram980 box27686_31_gram981
private theorem box27686_31_gram979_checked : box27686_31_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram978_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram979_run box27686_31_gram979_left_eq box27686_31_gram979_right_eq box27686_31_gram980_checked box27686_31_gram981_checked

private def box27686_31_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram978_right.bind (run row27686Orientation.signs 31 0x98408173807387a18471a9409740914090a381737653635287a1a9408493a9835273973140313270981061a587a380a3a073a65391436352a37143717031))).map Grid.toRows)
private def box27686_31_gram982_run0 : Option (Grid 12) := box27686_31_gram982_run0Rows.map Grid.ofRows
private theorem box27686_31_gram982_run0_eq : (box27686_31_gram978_right.bind (run row27686Orientation.signs 31 0x98408173807387a18471a9409740914090a381737653635287a1a9408493a9835273973140313270981061a587a380a3a073a65391436352a37143717031)) = box27686_31_gram982_run0 := by decide +kernel

private theorem box27686_31_gram982_run : box27686_31_gram978_right.bind (run row27686Orientation.signs 31 0x98408173807387a18471a9409740914090a381737653635287a1a9408493a9835273973140313270981061a587a380a3a073a65391436352a37143717031) = box27686_31_gram982_run0 :=
  box27686_31_gram982_run0_eq

private def box27686_31_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram982_run0 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram982_left : Option (Grid 12) := box27686_31_gram982_leftRows.map Grid.ofRows
private theorem box27686_31_gram982_left_eq : splitChild? row27686Orientation.signs box27686_31_gram982_run0 0 0 1 7 (-80846566055899) false = box27686_31_gram982_left := by decide +kernel

private def box27686_31_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram982_run0 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram982_right : Option (Grid 12) := box27686_31_gram982_rightRows.map Grid.ofRows
private theorem box27686_31_gram982_right_eq : splitChild? row27686Orientation.signs box27686_31_gram982_run0 0 0 1 7 (-80846566055899) true = box27686_31_gram982_right := by decide +kernel

private def box27686_31_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram982_left.bind (run row27686Orientation.signs 32 0x98b698a398739673769263525371862192a03270a940974086b996a561a597a396a395a392a382a390a3a9839873a2738273527381732173a073a6539543635275a19671a4715471a37163715371437197417031))).map Grid.toRows)
private def box27686_31_gram983_run0 : Option (Grid 12) := box27686_31_gram983_run0Rows.map Grid.ofRows
private theorem box27686_31_gram983_run0_eq : (box27686_31_gram982_left.bind (run row27686Orientation.signs 32 0x98b698a398739673769263525371862192a03270a940974086b996a561a597a396a395a392a382a390a3a9839873a2738273527381732173a073a6539543635275a19671a4715471a37163715371437197417031)) = box27686_31_gram983_run0 := by decide +kernel

private def box27686_31_gram983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram983_run0.bind (run row27686Orientation.signs 10 0x98b698a398739673769263525371862192a03270))).map Grid.toRows)
private def box27686_31_gram983_run32 : Option (Grid 12) := box27686_31_gram983_run32Rows.map Grid.ofRows
private theorem box27686_31_gram983_run32_eq : (box27686_31_gram983_run0.bind (run row27686Orientation.signs 10 0x98b698a398739673769263525371862192a03270)) = box27686_31_gram983_run32 := by decide +kernel

private theorem box27686_31_gram983_run : box27686_31_gram982_left.bind (run row27686Orientation.signs 42 0x98b698a398739673769263525371862192a03270a940974086b996a561a597a396a395a392a382a390a3a9839873a2738273527381732173a073a6539543635275a19671a4715471a37163715371437197417031) = box27686_31_gram983_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b698a398739673769263525371862192a03270a940974086b996a561a597a396a395a392a382a390a3a9839873a2738273527381732173a073a6539543635275a19671a4715471a37163715371437197417031 box27686_31_gram983_run0_eq (box27686_31_gram983_run32_eq)

def box27686_31_gram983 : Tree 12 := .close 42 0x98b698a398739673769263525371862192a03270a940974086b996a561a597a396a395a392a382a390a3a9839873a2738273527381732173a073a6539543635275a19671a4715471a37163715371437197417031
private theorem box27686_31_gram983_checked : box27686_31_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram982_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram983_run (by decide +kernel)

private def box27686_31_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram982_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a68598a396a398738573a6536352857153718741973186213270a94086b961a5a67587a396a382a390a38493a983a2738273527381732173a073a6539143635287a175a19671a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram984_run0 : Option (Grid 12) := box27686_31_gram984_run0Rows.map Grid.ofRows
private theorem box27686_31_gram984_run0_eq : (box27686_31_gram982_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a68598a396a398738573a6536352857153718741973186213270a94086b961a5a67587a396a382a390a38493a983a2738273527381732173a073a6539143635287a175a19671a471a3716371537143717031)) = box27686_31_gram984_run0 := by decide +kernel

private def box27686_31_gram984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram984_run0.bind (run row27686Orientation.signs 12 0x63a996b898b6a68598a396a398738573a653635285715371))).map Grid.toRows)
private def box27686_31_gram984_run32 : Option (Grid 12) := box27686_31_gram984_run32Rows.map Grid.ofRows
private theorem box27686_31_gram984_run32_eq : (box27686_31_gram984_run0.bind (run row27686Orientation.signs 12 0x63a996b898b6a68598a396a398738573a653635285715371)) = box27686_31_gram984_run32 := by decide +kernel

private theorem box27686_31_gram984_run : box27686_31_gram982_right.bind (run row27686Orientation.signs 44 0x63a996b898b6a68598a396a398738573a6536352857153718741973186213270a94086b961a5a67587a396a382a390a38493a983a2738273527381732173a073a6539143635287a175a19671a471a3716371537143717031) = box27686_31_gram984_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63a996b898b6a68598a396a398738573a6536352857153718741973186213270a94086b961a5a67587a396a382a390a38493a983a2738273527381732173a073a6539143635287a175a19671a471a3716371537143717031 box27686_31_gram984_run0_eq (box27686_31_gram984_run32_eq)

def box27686_31_gram984 : Tree 12 := .close 44 0x63a996b898b6a68598a396a398738573a6536352857153718741973186213270a94086b961a5a67587a396a382a390a38493a983a2738273527381732173a073a6539143635287a175a19671a471a3716371537143717031
private theorem box27686_31_gram984_checked : box27686_31_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram982_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram984_run (by decide +kernel)

def box27686_31_gram982 : Tree 12 := .split 31 0x98408173807387a18471a9409740914090a381737653635287a1a9408493a9835273973140313270981061a587a380a3a073a65391436352a37143717031 1 7 (-80846566055899) box27686_31_gram983 box27686_31_gram984
private theorem box27686_31_gram982_checked : box27686_31_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram978_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram982_run box27686_31_gram982_left_eq box27686_31_gram982_right_eq box27686_31_gram983_checked box27686_31_gram984_checked

def box27686_31_gram978 : Tree 12 := .split 8 0x632060525371a6755273507375a1a471 3 7 (4662040155617) box27686_31_gram979 box27686_31_gram982
private theorem box27686_31_gram978_checked : box27686_31_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram977_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram978_run box27686_31_gram978_left_eq box27686_31_gram978_right_eq box27686_31_gram979_checked box27686_31_gram982_checked

private def box27686_31_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram977_right.bind (run row27686Orientation.signs 9 0x6320605284a787a35273507387a175a1a471))).map Grid.toRows)
private def box27686_31_gram985_run0 : Option (Grid 12) := box27686_31_gram985_run0Rows.map Grid.ofRows
private theorem box27686_31_gram985_run0_eq : (box27686_31_gram977_right.bind (run row27686Orientation.signs 9 0x6320605284a787a35273507387a175a1a471)) = box27686_31_gram985_run0 := by decide +kernel

private theorem box27686_31_gram985_run : box27686_31_gram977_right.bind (run row27686Orientation.signs 9 0x6320605284a787a35273507387a175a1a471) = box27686_31_gram985_run0 :=
  box27686_31_gram985_run0_eq

private def box27686_31_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram985_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram985_left : Option (Grid 12) := box27686_31_gram985_leftRows.map Grid.ofRows
private theorem box27686_31_gram985_left_eq : splitChild? row27686Orientation.signs box27686_31_gram985_run0 0 0 3 7 (4662040155617) false = box27686_31_gram985_left := by decide +kernel

private def box27686_31_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram985_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram985_right : Option (Grid 12) := box27686_31_gram985_rightRows.map Grid.ofRows
private theorem box27686_31_gram985_right_eq : splitChild? row27686Orientation.signs box27686_31_gram985_run0 0 0 3 7 (4662040155617) true = box27686_31_gram985_right := by decide +kernel

private def box27686_31_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram985_left.bind (run row27686Orientation.signs 14 0x3270a94070515031403187a375a3a07350739143a371537143717031))).map Grid.toRows)
private def box27686_31_gram986_run0 : Option (Grid 12) := box27686_31_gram986_run0Rows.map Grid.ofRows
private theorem box27686_31_gram986_run0_eq : (box27686_31_gram985_left.bind (run row27686Orientation.signs 14 0x3270a94070515031403187a375a3a07350739143a371537143717031)) = box27686_31_gram986_run0 := by decide +kernel

private theorem box27686_31_gram986_run : box27686_31_gram985_left.bind (run row27686Orientation.signs 14 0x3270a94070515031403187a375a3a07350739143a371537143717031) = box27686_31_gram986_run0 :=
  box27686_31_gram986_run0_eq

private def box27686_31_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram986_run0 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram986_left : Option (Grid 12) := box27686_31_gram986_leftRows.map Grid.ofRows
private theorem box27686_31_gram986_left_eq : splitChild? row27686Orientation.signs box27686_31_gram986_run0 0 0 1 7 (-80846566055899) false = box27686_31_gram986_left := by decide +kernel

private def box27686_31_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram986_run0 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram986_right : Option (Grid 12) := box27686_31_gram986_rightRows.map Grid.ofRows
private theorem box27686_31_gram986_right_eq : splitChild? row27686Orientation.signs box27686_31_gram986_run0 0 0 1 7 (-80846566055899) true = box27686_31_gram986_right := by decide +kernel

private def box27686_31_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram986_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a398739673635276328621762163213270a940974086b961a596a390a398738273527381732173a073a6536352967153717051503140313270a9409840974061a5a67587a375a35273a0738073a65376539143635275a1a4718471a37163715371437197317031))).map Grid.toRows)
private def box27686_31_gram987_run0 : Option (Grid 12) := box27686_31_gram987_run0Rows.map Grid.ofRows
private theorem box27686_31_gram987_run0_eq : (box27686_31_gram986_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a398739673635276328621762163213270a940974086b961a596a390a398738273527381732173a073a6536352967153717051503140313270a9409840974061a5a67587a375a35273a0738073a65376539143635275a1a4718471a37163715371437197317031)) = box27686_31_gram987_run0 := by decide +kernel

private def box27686_31_gram987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram987_run0.bind (run row27686Orientation.signs 24 0x63a996b898b6a67575a398739673635276328621762163213270a940974086b961a596a390a398738273527381732173))).map Grid.toRows)
private def box27686_31_gram987_run32 : Option (Grid 12) := box27686_31_gram987_run32Rows.map Grid.ofRows
private theorem box27686_31_gram987_run32_eq : (box27686_31_gram987_run0.bind (run row27686Orientation.signs 24 0x63a996b898b6a67575a398739673635276328621762163213270a940974086b961a596a390a398738273527381732173)) = box27686_31_gram987_run32 := by decide +kernel

private theorem box27686_31_gram987_run : box27686_31_gram986_left.bind (run row27686Orientation.signs 56 0x63a996b898b6a67575a398739673635276328621762163213270a940974086b961a596a390a398738273527381732173a073a6536352967153717051503140313270a9409840974061a5a67587a375a35273a0738073a65376539143635275a1a4718471a37163715371437197317031) = box27686_31_gram987_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63a996b898b6a67575a398739673635276328621762163213270a940974086b961a596a390a398738273527381732173a073a6536352967153717051503140313270a9409840974061a5a67587a375a35273a0738073a65376539143635275a1a4718471a37163715371437197317031 box27686_31_gram987_run0_eq (box27686_31_gram987_run32_eq)

def box27686_31_gram987 : Tree 12 := .close 56 0x63a996b898b6a67575a398739673635276328621762163213270a940974086b961a596a390a398738273527381732173a073a6536352967153717051503140313270a9409840974061a5a67587a375a35273a0738073a65376539143635275a1a4718471a37163715371437197317031
private theorem box27686_31_gram987_checked : box27686_31_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram986_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram987_run (by decide +kernel)

private def box27686_31_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram986_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a398739652635276329571862192a03270a9409740914086b961a596a392a390a39873a2738273527381732173a073a653635287a1967153717051973140313270a940984061a5a67587a375a390a352738173a07380735073a65376539143635287a175a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram988_run0 : Option (Grid 12) := box27686_31_gram988_run0Rows.map Grid.ofRows
private theorem box27686_31_gram988_run0_eq : (box27686_31_gram986_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a398739652635276329571862192a03270a9409740914086b961a596a392a390a39873a2738273527381732173a073a653635287a1967153717051973140313270a940984061a5a67587a375a390a352738173a07380735073a65376539143635287a175a1a4718471a3716371537143717031)) = box27686_31_gram988_run0 := by decide +kernel

private def box27686_31_gram988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram988_run0.bind (run row27686Orientation.signs 30 0x63a996b898b6a67575a398739652635276329571862192a03270a9409740914086b961a596a392a390a39873a2738273527381732173a073a6536352))).map Grid.toRows)
private def box27686_31_gram988_run32 : Option (Grid 12) := box27686_31_gram988_run32Rows.map Grid.ofRows
private theorem box27686_31_gram988_run32_eq : (box27686_31_gram988_run0.bind (run row27686Orientation.signs 30 0x63a996b898b6a67575a398739652635276329571862192a03270a9409740914086b961a596a392a390a39873a2738273527381732173a073a6536352)) = box27686_31_gram988_run32 := by decide +kernel

private theorem box27686_31_gram988_run : box27686_31_gram986_right.bind (run row27686Orientation.signs 62 0x63a996b898b6a67575a398739652635276329571862192a03270a9409740914086b961a596a392a390a39873a2738273527381732173a073a653635287a1967153717051973140313270a940984061a5a67587a375a390a352738173a07380735073a65376539143635287a175a1a4718471a3716371537143717031) = box27686_31_gram988_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x63a996b898b6a67575a398739652635276329571862192a03270a9409740914086b961a596a392a390a39873a2738273527381732173a073a653635287a1967153717051973140313270a940984061a5a67587a375a390a352738173a07380735073a65376539143635287a175a1a4718471a3716371537143717031 box27686_31_gram988_run0_eq (box27686_31_gram988_run32_eq)

def box27686_31_gram988 : Tree 12 := .close 62 0x63a996b898b6a67575a398739652635276329571862192a03270a9409740914086b961a596a392a390a39873a2738273527381732173a073a653635287a1967153717051973140313270a940984061a5a67587a375a390a352738173a07380735073a65376539143635287a175a1a4718471a3716371537143717031
private theorem box27686_31_gram988_checked : box27686_31_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram986_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram988_run (by decide +kernel)

def box27686_31_gram986 : Tree 12 := .split 14 0x3270a94070515031403187a375a3a07350739143a371537143717031 1 7 (-80846566055899) box27686_31_gram987 box27686_31_gram988
private theorem box27686_31_gram986_checked : box27686_31_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram985_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram986_run box27686_31_gram986_left_eq box27686_31_gram986_right_eq box27686_31_gram987_checked box27686_31_gram988_checked

private def box27686_31_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram985_right.bind (run row27686Orientation.signs 7 0x4031327087a39143a37143717031))).map Grid.toRows)
private def box27686_31_gram989_run0 : Option (Grid 12) := box27686_31_gram989_run0Rows.map Grid.ofRows
private theorem box27686_31_gram989_run0_eq : (box27686_31_gram985_right.bind (run row27686Orientation.signs 7 0x4031327087a39143a37143717031)) = box27686_31_gram989_run0 := by decide +kernel

private theorem box27686_31_gram989_run : box27686_31_gram985_right.bind (run row27686Orientation.signs 7 0x4031327087a39143a37143717031) = box27686_31_gram989_run0 :=
  box27686_31_gram989_run0_eq

private def box27686_31_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram989_run0 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram989_left : Option (Grid 12) := box27686_31_gram989_leftRows.map Grid.ofRows
private theorem box27686_31_gram989_left_eq : splitChild? row27686Orientation.signs box27686_31_gram989_run0 0 0 1 7 (-80846566055899) false = box27686_31_gram989_left := by decide +kernel

private def box27686_31_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram989_run0 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram989_right : Option (Grid 12) := box27686_31_gram989_rightRows.map Grid.ofRows
private theorem box27686_31_gram989_right_eq : splitChild? row27686Orientation.signs box27686_31_gram989_run0 0 0 1 7 (-80846566055899) true = box27686_31_gram989_right := by decide +kernel

private def box27686_31_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram989_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6987396526352862192a09740954086b961a596a392a39873a27382735273817321735073a6536352967195715471537140313270a9409840974061a5a67587a35273a0738073a653765391439043635275a1a4718471a37163715371437197317031))).map Grid.toRows)
private def box27686_31_gram990_run0 : Option (Grid 12) := box27686_31_gram990_run0Rows.map Grid.ofRows
private theorem box27686_31_gram990_run0_eq : (box27686_31_gram989_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6987396526352862192a09740954086b961a596a392a39873a27382735273817321735073a6536352967195715471537140313270a9409840974061a5a67587a35273a0738073a653765391439043635275a1a4718471a37163715371437197317031)) = box27686_31_gram990_run0 := by decide +kernel

private def box27686_31_gram990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram990_run0.bind (run row27686Orientation.signs 20 0x63b8b39898b6987396526352862192a09740954086b961a596a392a39873a2738273527381732173))).map Grid.toRows)
private def box27686_31_gram990_run32 : Option (Grid 12) := box27686_31_gram990_run32Rows.map Grid.ofRows
private theorem box27686_31_gram990_run32_eq : (box27686_31_gram990_run0.bind (run row27686Orientation.signs 20 0x63b8b39898b6987396526352862192a09740954086b961a596a392a39873a2738273527381732173)) = box27686_31_gram990_run32 := by decide +kernel

private theorem box27686_31_gram990_run : box27686_31_gram989_left.bind (run row27686Orientation.signs 52 0x63b8b39898b6987396526352862192a09740954086b961a596a392a39873a27382735273817321735073a6536352967195715471537140313270a9409840974061a5a67587a35273a0738073a653765391439043635275a1a4718471a37163715371437197317031) = box27686_31_gram990_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b8b39898b6987396526352862192a09740954086b961a596a392a39873a27382735273817321735073a6536352967195715471537140313270a9409840974061a5a67587a35273a0738073a653765391439043635275a1a4718471a37163715371437197317031 box27686_31_gram990_run0_eq (box27686_31_gram990_run32_eq)

def box27686_31_gram990 : Tree 12 := .close 52 0x63b8b39898b6987396526352862192a09740954086b961a596a392a39873a27382735273817321735073a6536352967195715471537140313270a9409840974061a5a67587a35273a0738073a653765391439043635275a1a4718471a37163715371437197317031
private theorem box27686_31_gram990_checked : box27686_31_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram989_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram990_run (by decide +kernel)

private def box27686_31_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram989_right.bind (run row27686Orientation.signs 32 0x86b996b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a653635287a182a19671537170519731503140313270a940984061a5a67587a375a3a273527381732173a0738073a653765391439043635275a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram991_run0 : Option (Grid 12) := box27686_31_gram991_run0Rows.map Grid.ofRows
private theorem box27686_31_gram991_run0_eq : (box27686_31_gram989_right.bind (run row27686Orientation.signs 32 0x86b996b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a653635287a182a19671537170519731503140313270a940984061a5a67587a375a3a273527381732173a0738073a653765391439043635275a1a4718471a3716371537143717031)) = box27686_31_gram991_run0 := by decide +kernel

private def box27686_31_gram991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram991_run0.bind (run row27686Orientation.signs 27 0x86b996b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a653635287a182a1))).map Grid.toRows)
private def box27686_31_gram991_run32 : Option (Grid 12) := box27686_31_gram991_run32Rows.map Grid.ofRows
private theorem box27686_31_gram991_run32_eq : (box27686_31_gram991_run0.bind (run row27686Orientation.signs 27 0x86b996b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a653635287a182a1)) = box27686_31_gram991_run32 := by decide +kernel

private theorem box27686_31_gram991_run : box27686_31_gram989_right.bind (run row27686Orientation.signs 59 0x86b996b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a653635287a182a19671537170519731503140313270a940984061a5a67587a375a3a273527381732173a0738073a653765391439043635275a1a4718471a3716371537143717031) = box27686_31_gram991_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x86b996b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a653635287a182a19671537170519731503140313270a940984061a5a67587a375a3a273527381732173a0738073a653765391439043635275a1a4718471a3716371537143717031 box27686_31_gram991_run0_eq (box27686_31_gram991_run32_eq)

def box27686_31_gram991 : Tree 12 := .close 59 0x86b996b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a653635287a182a19671537170519731503140313270a940984061a5a67587a375a3a273527381732173a0738073a653765391439043635275a1a4718471a3716371537143717031
private theorem box27686_31_gram991_checked : box27686_31_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram989_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram991_run (by decide +kernel)

def box27686_31_gram989 : Tree 12 := .split 7 0x4031327087a39143a37143717031 1 7 (-80846566055899) box27686_31_gram990 box27686_31_gram991
private theorem box27686_31_gram989_checked : box27686_31_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram985_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram989_run box27686_31_gram989_left_eq box27686_31_gram989_right_eq box27686_31_gram990_checked box27686_31_gram991_checked

def box27686_31_gram985 : Tree 12 := .split 9 0x6320605284a787a35273507387a175a1a471 3 7 (4662040155617) box27686_31_gram986 box27686_31_gram989
private theorem box27686_31_gram985_checked : box27686_31_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram977_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram985_run box27686_31_gram985_left_eq box27686_31_gram985_right_eq box27686_31_gram986_checked box27686_31_gram989_checked

def box27686_31_gram977 : Tree 12 := .split 4 0x5371327075a17031 1 10 (130764448847996) box27686_31_gram978 box27686_31_gram985
theorem box27686_31_gram977_checked : box27686_31_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram965_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram977_run box27686_31_gram977_left_eq box27686_31_gram977_right_eq box27686_31_gram978_checked box27686_31_gram985_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
