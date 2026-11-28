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
private def box27686_29_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram891_left.bind (run row27686Orientation.signs 5 0x53714031327043717031))).map Grid.toRows)
private def box27686_29_gram892_run0 : Option (Grid 12) := box27686_29_gram892_run0Rows.map Grid.ofRows
private theorem box27686_29_gram892_run0_eq : (box27686_29_gram891_left.bind (run row27686Orientation.signs 5 0x53714031327043717031)) = box27686_29_gram892_run0 := by decide +kernel

private theorem box27686_29_gram892_run : box27686_29_gram891_left.bind (run row27686Orientation.signs 5 0x53714031327043717031) = box27686_29_gram892_run0 :=
  box27686_29_gram892_run0_eq

private def box27686_29_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram892_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram892_left : Option (Grid 12) := box27686_29_gram892_leftRows.map Grid.ofRows
private theorem box27686_29_gram892_left_eq : splitChild? row27686Orientation.signs box27686_29_gram892_run0 0 0 1 10 (130234901195555) false = box27686_29_gram892_left := by decide +kernel

private def box27686_29_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram892_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram892_right : Option (Grid 12) := box27686_29_gram892_rightRows.map Grid.ofRows
private theorem box27686_29_gram892_right_eq : splitChild? row27686Orientation.signs box27686_29_gram892_run0 0 0 1 10 (130234901195555) true = box27686_29_gram892_right := by decide +kernel

private def box27686_29_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram892_left.bind (run row27686Orientation.signs 25 0x874163208493605270515031a940984087a35273a07380735073847154715371a34184a7a67587a387a175a1a471a371a341))).map Grid.toRows)
private def box27686_29_gram893_run0 : Option (Grid 12) := box27686_29_gram893_run0Rows.map Grid.ofRows
private theorem box27686_29_gram893_run0_eq : (box27686_29_gram892_left.bind (run row27686Orientation.signs 25 0x874163208493605270515031a940984087a35273a07380735073847154715371a34184a7a67587a387a175a1a471a371a341)) = box27686_29_gram893_run0 := by decide +kernel

private theorem box27686_29_gram893_run : box27686_29_gram892_left.bind (run row27686Orientation.signs 25 0x874163208493605270515031a940984087a35273a07380735073847154715371a34184a7a67587a387a175a1a471a371a341) = box27686_29_gram893_run0 :=
  box27686_29_gram893_run0_eq

private def box27686_29_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram893_run0 0 0 3 7 (3761456756494) false).map Grid.toRows)
private def box27686_29_gram893_left : Option (Grid 12) := box27686_29_gram893_leftRows.map Grid.ofRows
private theorem box27686_29_gram893_left_eq : splitChild? row27686Orientation.signs box27686_29_gram893_run0 0 0 3 7 (3761456756494) false = box27686_29_gram893_left := by decide +kernel

private def box27686_29_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram893_run0 0 0 3 7 (3761456756494) true).map Grid.toRows)
private def box27686_29_gram893_right : Option (Grid 12) := box27686_29_gram893_rightRows.map Grid.ofRows
private theorem box27686_29_gram893_right_eq : splitChild? row27686Orientation.signs box27686_29_gram893_run0 0 0 3 7 (3761456756494) true = box27686_29_gram893_right := by decide +kernel

private def box27686_29_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram893_left.bind (run row27686Orientation.signs 32 0x429696a564a5a695a9659265a693967376926492956263529671957163b996b8b398917498a39783987352734231862192a03270a940974061a587a392a390a3a983a273827381732173a073a6537653635270518741a34150314031327097a387a38493527381735073a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram894_run0 : Option (Grid 12) := box27686_29_gram894_run0Rows.map Grid.ofRows
private theorem box27686_29_gram894_run0_eq : (box27686_29_gram893_left.bind (run row27686Orientation.signs 32 0x429696a564a5a695a9659265a693967376926492956263529671957163b996b8b398917498a39783987352734231862192a03270a940974061a587a392a390a3a983a273827381732173a073a6537653635270518741a34150314031327097a387a38493527381735073a3715371437170313270)) = box27686_29_gram894_run0 := by decide +kernel

private def box27686_29_gram894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram894_run0.bind (run row27686Orientation.signs 26 0x429696a564a5a695a9659265a693967376926492956263529671957163b996b8b398917498a39783987352734231862192a03270))).map Grid.toRows)
private def box27686_29_gram894_run32 : Option (Grid 12) := box27686_29_gram894_run32Rows.map Grid.ofRows
private theorem box27686_29_gram894_run32_eq : (box27686_29_gram894_run0.bind (run row27686Orientation.signs 26 0x429696a564a5a695a9659265a693967376926492956263529671957163b996b8b398917498a39783987352734231862192a03270)) = box27686_29_gram894_run32 := by decide +kernel

private theorem box27686_29_gram894_run : box27686_29_gram893_left.bind (run row27686Orientation.signs 58 0x429696a564a5a695a9659265a693967376926492956263529671957163b996b8b398917498a39783987352734231862192a03270a940974061a587a392a390a3a983a273827381732173a073a6537653635270518741a34150314031327097a387a38493527381735073a3715371437170313270) = box27686_29_gram894_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x429696a564a5a695a9659265a693967376926492956263529671957163b996b8b398917498a39783987352734231862192a03270a940974061a587a392a390a3a983a273827381732173a073a6537653635270518741a34150314031327097a387a38493527381735073a3715371437170313270 box27686_29_gram894_run0_eq (box27686_29_gram894_run32_eq)

def box27686_29_gram894 : Tree 12 := .close 58 0x429696a564a5a695a9659265a693967376926492956263529671957163b996b8b398917498a39783987352734231862192a03270a940974061a587a392a390a3a983a273827381732173a073a6537653635270518741a34150314031327097a387a38493527381735073a3715371437170313270
private theorem box27686_29_gram894_checked : box27686_29_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram893_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram894_run (by decide +kernel)

private def box27686_29_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram893_right.bind (run row27686Orientation.signs 32 0x21656182826186b996b898a396a398738173a6536352967187418621a940974061a590a38273527381732173a65376536352874140313270a940917497a387a38493a98352738173a073a37163715371437170313270))).map Grid.toRows)
private def box27686_29_gram895_run0 : Option (Grid 12) := box27686_29_gram895_run0Rows.map Grid.ofRows
private theorem box27686_29_gram895_run0_eq : (box27686_29_gram893_right.bind (run row27686Orientation.signs 32 0x21656182826186b996b898a396a398738173a6536352967187418621a940974061a590a38273527381732173a65376536352874140313270a940917497a387a38493a98352738173a073a37163715371437170313270)) = box27686_29_gram895_run0 := by decide +kernel

private def box27686_29_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram895_run0.bind (run row27686Orientation.signs 11 0x21656182826186b996b898a396a398738173a6536352))).map Grid.toRows)
private def box27686_29_gram895_run32 : Option (Grid 12) := box27686_29_gram895_run32Rows.map Grid.ofRows
private theorem box27686_29_gram895_run32_eq : (box27686_29_gram895_run0.bind (run row27686Orientation.signs 11 0x21656182826186b996b898a396a398738173a6536352)) = box27686_29_gram895_run32 := by decide +kernel

private theorem box27686_29_gram895_run : box27686_29_gram893_right.bind (run row27686Orientation.signs 43 0x21656182826186b996b898a396a398738173a6536352967187418621a940974061a590a38273527381732173a65376536352874140313270a940917497a387a38493a98352738173a073a37163715371437170313270) = box27686_29_gram895_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x21656182826186b996b898a396a398738173a6536352967187418621a940974061a590a38273527381732173a65376536352874140313270a940917497a387a38493a98352738173a073a37163715371437170313270 box27686_29_gram895_run0_eq (box27686_29_gram895_run32_eq)

def box27686_29_gram895 : Tree 12 := .close 43 0x21656182826186b996b898a396a398738173a6536352967187418621a940974061a590a38273527381732173a65376536352874140313270a940917497a387a38493a98352738173a073a37163715371437170313270
private theorem box27686_29_gram895_checked : box27686_29_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram893_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram895_run (by decide +kernel)

def box27686_29_gram893 : Tree 12 := .split 25 0x874163208493605270515031a940984087a35273a07380735073847154715371a34184a7a67587a387a175a1a471a371a341 3 7 (3761456756494) box27686_29_gram894 box27686_29_gram895
private theorem box27686_29_gram893_checked : box27686_29_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram892_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram893_run box27686_29_gram893_left_eq box27686_29_gram893_right_eq box27686_29_gram894_checked box27686_29_gram895_checked

private def box27686_29_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram892_right.bind (run row27686Orientation.signs 24 0x98408493605284715031a940984087a384935273a07380735371a34184a7a67587a39853954387a175a154a1a471a341))).map Grid.toRows)
private def box27686_29_gram896_run0 : Option (Grid 12) := box27686_29_gram896_run0Rows.map Grid.ofRows
private theorem box27686_29_gram896_run0_eq : (box27686_29_gram892_right.bind (run row27686Orientation.signs 24 0x98408493605284715031a940984087a384935273a07380735371a34184a7a67587a39853954387a175a154a1a471a341)) = box27686_29_gram896_run0 := by decide +kernel

private theorem box27686_29_gram896_run : box27686_29_gram892_right.bind (run row27686Orientation.signs 24 0x98408493605284715031a940984087a384935273a07380735371a34184a7a67587a39853954387a175a154a1a471a341) = box27686_29_gram896_run0 :=
  box27686_29_gram896_run0_eq

private def box27686_29_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram896_run0 0 0 3 7 (3761456756494) false).map Grid.toRows)
private def box27686_29_gram896_left : Option (Grid 12) := box27686_29_gram896_leftRows.map Grid.ofRows
private theorem box27686_29_gram896_left_eq : splitChild? row27686Orientation.signs box27686_29_gram896_run0 0 0 3 7 (3761456756494) false = box27686_29_gram896_left := by decide +kernel

private def box27686_29_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram896_run0 0 0 3 7 (3761456756494) true).map Grid.toRows)
private def box27686_29_gram896_right : Option (Grid 12) := box27686_29_gram896_rightRows.map Grid.ofRows
private theorem box27686_29_gram896_right_eq : splitChild? row27686Orientation.signs box27686_29_gram896_run0 0 0 3 7 (3761456756494) true = box27686_29_gram896_right := by decide +kernel

private def box27686_29_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram896_left.bind (run row27686Orientation.signs 17 0x849398735273327098409740632097a387a390a38493a983a0738073a37143717031))).map Grid.toRows)
private def box27686_29_gram897_run0 : Option (Grid 12) := box27686_29_gram897_run0Rows.map Grid.ofRows
private theorem box27686_29_gram897_run0_eq : (box27686_29_gram896_left.bind (run row27686Orientation.signs 17 0x849398735273327098409740632097a387a390a38493a983a0738073a37143717031)) = box27686_29_gram897_run0 := by decide +kernel

private theorem box27686_29_gram897_run : box27686_29_gram896_left.bind (run row27686Orientation.signs 17 0x849398735273327098409740632097a387a390a38493a983a0738073a37143717031) = box27686_29_gram897_run0 :=
  box27686_29_gram897_run0_eq

private def box27686_29_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram897_run0 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram897_left : Option (Grid 12) := box27686_29_gram897_leftRows.map Grid.ofRows
private theorem box27686_29_gram897_left_eq : splitChild? row27686Orientation.signs box27686_29_gram897_run0 0 0 1 7 (-91202914284632) false = box27686_29_gram897_left := by decide +kernel

private def box27686_29_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram897_run0 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram897_right : Option (Grid 12) := box27686_29_gram897_rightRows.map Grid.ofRows
private theorem box27686_29_gram897_right_eq : splitChild? row27686Orientation.signs box27686_29_gram897_run0 0 0 1 7 (-91202914284632) true = box27686_29_gram897_right := by decide +kernel

private def box27686_29_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram897_left.bind (run row27686Orientation.signs 32 0x85a2856285328261862186b996b8529661a592a3987396739573a2738273527381732173a653769263529671957153718741862192a082703270a9409740914061a597a387a392a390a380a38493a983a2738273527381732173a0738073a65376539143635275a1a4718471a37163715371437187417031))).map Grid.toRows)
private def box27686_29_gram898_run0 : Option (Grid 12) := box27686_29_gram898_run0Rows.map Grid.ofRows
private theorem box27686_29_gram898_run0_eq : (box27686_29_gram897_left.bind (run row27686Orientation.signs 32 0x85a2856285328261862186b996b8529661a592a3987396739573a2738273527381732173a653769263529671957153718741862192a082703270a9409740914061a597a387a392a390a380a38493a983a2738273527381732173a0738073a65376539143635275a1a4718471a37163715371437187417031)) = box27686_29_gram898_run0 := by decide +kernel

private def box27686_29_gram898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram898_run0.bind (run row27686Orientation.signs 28 0x85a2856285328261862186b996b8529661a592a3987396739573a2738273527381732173a653769263529671957153718741862192a08270))).map Grid.toRows)
private def box27686_29_gram898_run32 : Option (Grid 12) := box27686_29_gram898_run32Rows.map Grid.ofRows
private theorem box27686_29_gram898_run32_eq : (box27686_29_gram898_run0.bind (run row27686Orientation.signs 28 0x85a2856285328261862186b996b8529661a592a3987396739573a2738273527381732173a653769263529671957153718741862192a08270)) = box27686_29_gram898_run32 := by decide +kernel

private theorem box27686_29_gram898_run : box27686_29_gram897_left.bind (run row27686Orientation.signs 60 0x85a2856285328261862186b996b8529661a592a3987396739573a2738273527381732173a653769263529671957153718741862192a082703270a9409740914061a597a387a392a390a380a38493a983a2738273527381732173a0738073a65376539143635275a1a4718471a37163715371437187417031) = box27686_29_gram898_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x85a2856285328261862186b996b8529661a592a3987396739573a2738273527381732173a653769263529671957153718741862192a082703270a9409740914061a597a387a392a390a380a38493a983a2738273527381732173a0738073a65376539143635275a1a4718471a37163715371437187417031 box27686_29_gram898_run0_eq (box27686_29_gram898_run32_eq)

def box27686_29_gram898 : Tree 12 := .close 60 0x85a2856285328261862186b996b8529661a592a3987396739573a2738273527381732173a653769263529671957153718741862192a082703270a9409740914061a597a387a392a390a380a38493a983a2738273527381732173a0738073a65376539143635275a1a4718471a37163715371437187417031
private theorem box27686_29_gram898_checked : box27686_29_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram897_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram898_run (by decide +kernel)

private def box27686_29_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram897_right.bind (run row27686Orientation.signs 32 0x98b698739673635286217621974086b961a596a398738273527381732173a6536352967140313270a94061a5a67587a3a65376539143635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram899_run0 : Option (Grid 12) := box27686_29_gram899_run0Rows.map Grid.ofRows
private theorem box27686_29_gram899_run0_eq : (box27686_29_gram897_right.bind (run row27686Orientation.signs 32 0x98b698739673635286217621974086b961a596a398738273527381732173a6536352967140313270a94061a5a67587a3a65376539143635275a1a3716371537143717031)) = box27686_29_gram899_run0 := by decide +kernel

private def box27686_29_gram899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram899_run0.bind (run row27686Orientation.signs 2 0x98b69873))).map Grid.toRows)
private def box27686_29_gram899_run32 : Option (Grid 12) := box27686_29_gram899_run32Rows.map Grid.ofRows
private theorem box27686_29_gram899_run32_eq : (box27686_29_gram899_run0.bind (run row27686Orientation.signs 2 0x98b69873)) = box27686_29_gram899_run32 := by decide +kernel

private theorem box27686_29_gram899_run : box27686_29_gram897_right.bind (run row27686Orientation.signs 34 0x98b698739673635286217621974086b961a596a398738273527381732173a6536352967140313270a94061a5a67587a3a65376539143635275a1a3716371537143717031) = box27686_29_gram899_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b698739673635286217621974086b961a596a398738273527381732173a6536352967140313270a94061a5a67587a3a65376539143635275a1a3716371537143717031 box27686_29_gram899_run0_eq (box27686_29_gram899_run32_eq)

def box27686_29_gram899 : Tree 12 := .close 34 0x98b698739673635286217621974086b961a596a398738273527381732173a6536352967140313270a94061a5a67587a3a65376539143635275a1a3716371537143717031
private theorem box27686_29_gram899_checked : box27686_29_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram897_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram899_run (by decide +kernel)

def box27686_29_gram897 : Tree 12 := .split 17 0x849398735273327098409740632097a387a390a38493a983a0738073a37143717031 1 7 (-91202914284632) box27686_29_gram898 box27686_29_gram899
private theorem box27686_29_gram897_checked : box27686_29_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram896_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram897_run box27686_29_gram897_left_eq box27686_29_gram897_right_eq box27686_29_gram898_checked box27686_29_gram899_checked

private def box27686_29_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram896_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58273a62161a587939873a65376536352a9409740632090a3a983a2735273217340313270a940984097a387a390a38493a983a0739143a371537143717031))).map Grid.toRows)
private def box27686_29_gram900_run0 : Option (Grid 12) := box27686_29_gram900_run0Rows.map Grid.ofRows
private theorem box27686_29_gram900_run0_eq : (box27686_29_gram896_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58273a62161a587939873a65376536352a9409740632090a3a983a2735273217340313270a940984097a387a390a38493a983a0739143a371537143717031)) = box27686_29_gram900_run0 := by decide +kernel

private def box27686_29_gram900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram900_run0.bind (run row27686Orientation.signs 16 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a621))).map Grid.toRows)
private def box27686_29_gram900_run32 : Option (Grid 12) := box27686_29_gram900_run32Rows.map Grid.ofRows
private theorem box27686_29_gram900_run32_eq : (box27686_29_gram900_run0.bind (run row27686Orientation.signs 16 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a621)) = box27686_29_gram900_run32 := by decide +kernel

private theorem box27686_29_gram900_run : box27686_29_gram896_right.bind (run row27686Orientation.signs 48 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58273a62161a587939873a65376536352a9409740632090a3a983a2735273217340313270a940984097a387a390a38493a983a0739143a371537143717031) = box27686_29_gram900_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58273a62161a587939873a65376536352a9409740632090a3a983a2735273217340313270a940984097a387a390a38493a983a0739143a371537143717031 box27686_29_gram900_run0_eq (box27686_29_gram900_run32_eq)

private def box27686_29_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram900_run32 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram900_left : Option (Grid 12) := box27686_29_gram900_leftRows.map Grid.ofRows
private theorem box27686_29_gram900_left_eq : splitChild? row27686Orientation.signs box27686_29_gram900_run32 0 0 1 7 (-91202914284632) false = box27686_29_gram900_left := by decide +kernel

private def box27686_29_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram900_run32 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram900_right : Option (Grid 12) := box27686_29_gram900_rightRows.map Grid.ofRows
private theorem box27686_29_gram900_right_eq : splitChild? row27686Orientation.signs box27686_29_gram900_run32 0 0 1 7 (-91202914284632) true = box27686_29_gram900_right := by decide +kernel

private def box27686_29_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram900_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a398739673827381732173a65376926352862192a082703270a940974086b961a587a396a392a390a380a3a983527381732173a0738073a653635275a19671a471a371637153717031))).map Grid.toRows)
private def box27686_29_gram901_run0 : Option (Grid 12) := box27686_29_gram901_run0Rows.map Grid.ofRows
private theorem box27686_29_gram901_run0_eq : (box27686_29_gram900_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a398739673827381732173a65376926352862192a082703270a940974086b961a587a396a392a390a380a3a983527381732173a0738073a653635275a19671a471a371637153717031)) = box27686_29_gram901_run0 := by decide +kernel

private def box27686_29_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram901_run0.bind (run row27686Orientation.signs 9 0x862186b996b861a598a39873967382738173))).map Grid.toRows)
private def box27686_29_gram901_run32 : Option (Grid 12) := box27686_29_gram901_run32Rows.map Grid.ofRows
private theorem box27686_29_gram901_run32_eq : (box27686_29_gram901_run0.bind (run row27686Orientation.signs 9 0x862186b996b861a598a39873967382738173)) = box27686_29_gram901_run32 := by decide +kernel

private theorem box27686_29_gram901_run : box27686_29_gram900_left.bind (run row27686Orientation.signs 41 0x862186b996b861a598a398739673827381732173a65376926352862192a082703270a940974086b961a587a396a392a390a380a3a983527381732173a0738073a653635275a19671a471a371637153717031) = box27686_29_gram901_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x862186b996b861a598a398739673827381732173a65376926352862192a082703270a940974086b961a587a396a392a390a380a3a983527381732173a0738073a653635275a19671a471a371637153717031 box27686_29_gram901_run0_eq (box27686_29_gram901_run32_eq)

def box27686_29_gram901 : Tree 12 := .close 41 0x862186b996b861a598a398739673827381732173a65376926352862192a082703270a940974086b961a587a396a392a390a380a3a983527381732173a0738073a653635275a19671a471a371637153717031
private theorem box27686_29_gram901_checked : box27686_29_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram900_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram901_run (by decide +kernel)

private def box27686_29_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram900_right.bind (run row27686Orientation.signs 32 0x817381628732826186b996b861a598739673827381732173a6537692635253718741862192a082703270a940974086b984a761a597a387a396a390a380a38493a983a273527381732173a0738073635275a19671a471a3716371537143717031a621))).map Grid.toRows)
private def box27686_29_gram902_run0 : Option (Grid 12) := box27686_29_gram902_run0Rows.map Grid.ofRows
private theorem box27686_29_gram902_run0_eq : (box27686_29_gram900_right.bind (run row27686Orientation.signs 32 0x817381628732826186b996b861a598739673827381732173a6537692635253718741862192a082703270a940974086b984a761a597a387a396a390a380a38493a983a273527381732173a0738073635275a19671a471a3716371537143717031a621)) = box27686_29_gram902_run0 := by decide +kernel

private def box27686_29_gram902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram902_run0.bind (run row27686Orientation.signs 17 0x817381628732826186b996b861a598739673827381732173a6537692635253718741))).map Grid.toRows)
private def box27686_29_gram902_run32 : Option (Grid 12) := box27686_29_gram902_run32Rows.map Grid.ofRows
private theorem box27686_29_gram902_run32_eq : (box27686_29_gram902_run0.bind (run row27686Orientation.signs 17 0x817381628732826186b996b861a598739673827381732173a6537692635253718741)) = box27686_29_gram902_run32 := by decide +kernel

private theorem box27686_29_gram902_run : box27686_29_gram900_right.bind (run row27686Orientation.signs 49 0x817381628732826186b996b861a598739673827381732173a6537692635253718741862192a082703270a940974086b984a761a597a387a396a390a380a38493a983a273527381732173a0738073635275a19671a471a3716371537143717031a621) = box27686_29_gram902_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x817381628732826186b996b861a598739673827381732173a6537692635253718741862192a082703270a940974086b984a761a597a387a396a390a380a38493a983a273527381732173a0738073635275a19671a471a3716371537143717031a621 box27686_29_gram902_run0_eq (box27686_29_gram902_run32_eq)

def box27686_29_gram902 : Tree 12 := .close 49 0x817381628732826186b996b861a598739673827381732173a6537692635253718741862192a082703270a940974086b984a761a597a387a396a390a380a38493a983a273527381732173a0738073635275a19671a471a3716371537143717031a621
private theorem box27686_29_gram902_checked : box27686_29_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram900_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram902_run (by decide +kernel)

def box27686_29_gram900 : Tree 12 := .split 48 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58273a62161a587939873a65376536352a9409740632090a3a983a2735273217340313270a940984097a387a390a38493a983a0739143a371537143717031 1 7 (-91202914284632) box27686_29_gram901 box27686_29_gram902
private theorem box27686_29_gram900_checked : box27686_29_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram896_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram900_run box27686_29_gram900_left_eq box27686_29_gram900_right_eq box27686_29_gram901_checked box27686_29_gram902_checked

def box27686_29_gram896 : Tree 12 := .split 24 0x98408493605284715031a940984087a384935273a07380735371a34184a7a67587a39853954387a175a154a1a471a341 3 7 (3761456756494) box27686_29_gram897 box27686_29_gram900
private theorem box27686_29_gram896_checked : box27686_29_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram892_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram896_run box27686_29_gram896_left_eq box27686_29_gram896_right_eq box27686_29_gram897_checked box27686_29_gram900_checked

def box27686_29_gram892 : Tree 12 := .split 5 0x53714031327043717031 1 10 (130234901195555) box27686_29_gram893 box27686_29_gram896
theorem box27686_29_gram892_checked : box27686_29_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram891_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram892_run box27686_29_gram892_left_eq box27686_29_gram892_right_eq box27686_29_gram893_checked box27686_29_gram896_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
