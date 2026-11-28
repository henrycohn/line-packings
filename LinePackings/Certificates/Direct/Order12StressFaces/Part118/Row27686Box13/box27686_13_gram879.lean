module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram878_left.bind (run row27686Orientation.signs 12 0x50414031547143714351a94197419541917375a154716371))).map Grid.toRows)
private def box27686_13_gram879_run0 : Option (Grid 12) := box27686_13_gram879_run0Rows.map Grid.ofRows
private theorem box27686_13_gram879_run0_eq : (box27686_13_gram878_left.bind (run row27686Orientation.signs 12 0x50414031547143714351a94197419541917375a154716371)) = box27686_13_gram879_run0 := by decide +kernel

private theorem box27686_13_gram879_run : box27686_13_gram878_left.bind (run row27686Orientation.signs 12 0x50414031547143714351a94197419541917375a154716371) = box27686_13_gram879_run0 :=
  box27686_13_gram879_run0_eq

private def box27686_13_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram879_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram879_left : Option (Grid 12) := box27686_13_gram879_leftRows.map Grid.ofRows
private theorem box27686_13_gram879_left_eq : splitChild? row27686Orientation.signs box27686_13_gram879_run0 0 0 1 10 (136710626180799) false = box27686_13_gram879_left := by decide +kernel

private def box27686_13_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram879_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram879_right : Option (Grid 12) := box27686_13_gram879_rightRows.map Grid.ofRows
private theorem box27686_13_gram879_right_eq : splitChild? row27686Orientation.signs box27686_13_gram879_run0 0 0 1 10 (136710626180799) true = box27686_13_gram879_right := by decide +kernel

private def box27686_13_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram879_left.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_13_gram880_run0 : Option (Grid 12) := box27686_13_gram880_run0Rows.map Grid.ofRows
private theorem box27686_13_gram880_run0_eq : (box27686_13_gram879_left.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_13_gram880_run0 := by decide +kernel

private theorem box27686_13_gram880_run : box27686_13_gram879_left.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_13_gram880_run0 :=
  box27686_13_gram880_run0_eq

private def box27686_13_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram880_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram880_left : Option (Grid 12) := box27686_13_gram880_leftRows.map Grid.ofRows
private theorem box27686_13_gram880_left_eq : splitChild? row27686Orientation.signs box27686_13_gram880_run0 0 0 3 7 (50635630354203) false = box27686_13_gram880_left := by decide +kernel

private def box27686_13_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram880_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram880_right : Option (Grid 12) := box27686_13_gram880_rightRows.map Grid.ofRows
private theorem box27686_13_gram880_right_eq : splitChild? row27686Orientation.signs box27686_13_gram880_run0 0 0 3 7 (50635630354203) true = box27686_13_gram880_right := by decide +kernel

private def box27686_13_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram880_left.bind (run row27686Orientation.signs 24 0x981091749783807387a181939173917497839873984087938493807398719740914084a787a3a3414031914343717031))).map Grid.toRows)
private def box27686_13_gram881_run0 : Option (Grid 12) := box27686_13_gram881_run0Rows.map Grid.ofRows
private theorem box27686_13_gram881_run0_eq : (box27686_13_gram880_left.bind (run row27686Orientation.signs 24 0x981091749783807387a181939173917497839873984087938493807398719740914084a787a3a3414031914343717031)) = box27686_13_gram881_run0 := by decide +kernel

private theorem box27686_13_gram881_run : box27686_13_gram880_left.bind (run row27686Orientation.signs 24 0x981091749783807387a181939173917497839873984087938493807398719740914084a787a3a3414031914343717031) = box27686_13_gram881_run0 :=
  box27686_13_gram881_run0_eq

def box27686_13_gram881 : Tree 12 := .close 24 0x981091749783807387a181939173917497839873984087938493807398719740914084a787a3a3414031914343717031
private theorem box27686_13_gram881_checked : box27686_13_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram880_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram881_run (by decide +kernel)

private def box27686_13_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram880_right.bind (run row27686Orientation.signs 4 0x9173403187a34371))).map Grid.toRows)
private def box27686_13_gram882_run0 : Option (Grid 12) := box27686_13_gram882_run0Rows.map Grid.ofRows
private theorem box27686_13_gram882_run0_eq : (box27686_13_gram880_right.bind (run row27686Orientation.signs 4 0x9173403187a34371)) = box27686_13_gram882_run0 := by decide +kernel

private theorem box27686_13_gram882_run : box27686_13_gram880_right.bind (run row27686Orientation.signs 4 0x9173403187a34371) = box27686_13_gram882_run0 :=
  box27686_13_gram882_run0_eq

private def box27686_13_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram882_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram882_left : Option (Grid 12) := box27686_13_gram882_leftRows.map Grid.ofRows
private theorem box27686_13_gram882_left_eq : splitChild? row27686Orientation.signs box27686_13_gram882_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram882_left := by decide +kernel

private def box27686_13_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram882_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram882_right : Option (Grid 12) := box27686_13_gram882_rightRows.map Grid.ofRows
private theorem box27686_13_gram882_right_eq : splitChild? row27686Orientation.signs box27686_13_gram882_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram882_right := by decide +kernel

private def box27686_13_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram882_left.bind (run row27686Orientation.signs 18 0xa094a9839073a34198a09870a9409740a37587a3a983a073807375a1a471a37175317031))).map Grid.toRows)
private def box27686_13_gram883_run0 : Option (Grid 12) := box27686_13_gram883_run0Rows.map Grid.ofRows
private theorem box27686_13_gram883_run0_eq : (box27686_13_gram882_left.bind (run row27686Orientation.signs 18 0xa094a9839073a34198a09870a9409740a37587a3a983a073807375a1a471a37175317031)) = box27686_13_gram883_run0 := by decide +kernel

private theorem box27686_13_gram883_run : box27686_13_gram882_left.bind (run row27686Orientation.signs 18 0xa094a9839073a34198a09870a9409740a37587a3a983a073807375a1a471a37175317031) = box27686_13_gram883_run0 :=
  box27686_13_gram883_run0_eq

def box27686_13_gram883 : Tree 12 := .close 18 0xa094a9839073a34198a09870a9409740a37587a3a983a073807375a1a471a37175317031
private theorem box27686_13_gram883_checked : box27686_13_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram882_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram883_run (by decide +kernel)

private def box27686_13_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram882_right.bind (run row27686Orientation.signs 23 0x10a550a4a194a094917497a3a493a983a3415431403198a09870a940974087a380a3a983a073a471a37143717031))).map Grid.toRows)
private def box27686_13_gram884_run0 : Option (Grid 12) := box27686_13_gram884_run0Rows.map Grid.ofRows
private theorem box27686_13_gram884_run0_eq : (box27686_13_gram882_right.bind (run row27686Orientation.signs 23 0x10a550a4a194a094917497a3a493a983a3415431403198a09870a940974087a380a3a983a073a471a37143717031)) = box27686_13_gram884_run0 := by decide +kernel

private theorem box27686_13_gram884_run : box27686_13_gram882_right.bind (run row27686Orientation.signs 23 0x10a550a4a194a094917497a3a493a983a3415431403198a09870a940974087a380a3a983a073a471a37143717031) = box27686_13_gram884_run0 :=
  box27686_13_gram884_run0_eq

def box27686_13_gram884 : Tree 12 := .close 23 0x10a550a4a194a094917497a3a493a983a3415431403198a09870a940974087a380a3a983a073a471a37143717031
private theorem box27686_13_gram884_checked : box27686_13_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram882_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram884_run (by decide +kernel)

def box27686_13_gram882 : Tree 12 := .split 4 0x9173403187a34371 1 7 (-101878972027680) box27686_13_gram883 box27686_13_gram884
private theorem box27686_13_gram882_checked : box27686_13_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram880_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram882_run box27686_13_gram882_left_eq box27686_13_gram882_right_eq box27686_13_gram883_checked box27686_13_gram884_checked

def box27686_13_gram880 : Tree 12 := .split 3 0xa341a471a051 3 7 (50635630354203) box27686_13_gram881 box27686_13_gram882
private theorem box27686_13_gram880_checked : box27686_13_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram879_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram880_run box27686_13_gram880_left_eq box27686_13_gram880_right_eq box27686_13_gram881_checked box27686_13_gram882_checked

private def box27686_13_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram879_right.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_13_gram885_run0 : Option (Grid 12) := box27686_13_gram885_run0Rows.map Grid.ofRows
private theorem box27686_13_gram885_run0_eq : (box27686_13_gram879_right.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_13_gram885_run0 := by decide +kernel

private theorem box27686_13_gram885_run : box27686_13_gram879_right.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_13_gram885_run0 :=
  box27686_13_gram885_run0_eq

private def box27686_13_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram885_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram885_left : Option (Grid 12) := box27686_13_gram885_leftRows.map Grid.ofRows
private theorem box27686_13_gram885_left_eq : splitChild? row27686Orientation.signs box27686_13_gram885_run0 0 0 3 7 (50635630354203) false = box27686_13_gram885_left := by decide +kernel

private def box27686_13_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram885_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram885_right : Option (Grid 12) := box27686_13_gram885_rightRows.map Grid.ofRows
private theorem box27686_13_gram885_right_eq : splitChild? row27686Orientation.signs box27686_13_gram885_run0 0 0 3 7 (50635630354203) true = box27686_13_gram885_right := by decide +kernel

private def box27686_13_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram885_left.bind (run row27686Orientation.signs 28 0xa273807332a08493a27332a098408493a27332a09840a27332a08493a27332a084a798a387a3a273a34140313270a940a073807343717031))).map Grid.toRows)
private def box27686_13_gram886_run0 : Option (Grid 12) := box27686_13_gram886_run0Rows.map Grid.ofRows
private theorem box27686_13_gram886_run0_eq : (box27686_13_gram885_left.bind (run row27686Orientation.signs 28 0xa273807332a08493a27332a098408493a27332a09840a27332a08493a27332a084a798a387a3a273a34140313270a940a073807343717031)) = box27686_13_gram886_run0 := by decide +kernel

private theorem box27686_13_gram886_run : box27686_13_gram885_left.bind (run row27686Orientation.signs 28 0xa273807332a08493a27332a098408493a27332a09840a27332a08493a27332a084a798a387a3a273a34140313270a940a073807343717031) = box27686_13_gram886_run0 :=
  box27686_13_gram886_run0_eq

private def box27686_13_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram886_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram886_left : Option (Grid 12) := box27686_13_gram886_leftRows.map Grid.ofRows
private theorem box27686_13_gram886_left_eq : splitChild? row27686Orientation.signs box27686_13_gram886_run0 0 0 1 10 (148321177565173) false = box27686_13_gram886_left := by decide +kernel

private def box27686_13_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram886_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram886_right : Option (Grid 12) := box27686_13_gram886_rightRows.map Grid.ofRows
private theorem box27686_13_gram886_right_eq : splitChild? row27686Orientation.signs box27686_13_gram886_run0 0 0 1 10 (148321177565173) true = box27686_13_gram886_right := by decide +kernel

private def box27686_13_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram886_left.bind (run row27686Orientation.signs 21 0x93a898a3a983a341a94043a79873a49087a390a3a983a073a341a9409840974084a787a3a471a051a341))).map Grid.toRows)
private def box27686_13_gram887_run0 : Option (Grid 12) := box27686_13_gram887_run0Rows.map Grid.ofRows
private theorem box27686_13_gram887_run0_eq : (box27686_13_gram886_left.bind (run row27686Orientation.signs 21 0x93a898a3a983a341a94043a79873a49087a390a3a983a073a341a9409840974084a787a3a471a051a341)) = box27686_13_gram887_run0 := by decide +kernel

private theorem box27686_13_gram887_run : box27686_13_gram886_left.bind (run row27686Orientation.signs 21 0x93a898a3a983a341a94043a79873a49087a390a3a983a073a341a9409840974084a787a3a471a051a341) = box27686_13_gram887_run0 :=
  box27686_13_gram887_run0_eq

def box27686_13_gram887 : Tree 12 := .close 21 0x93a898a3a983a341a94043a79873a49087a390a3a983a073a341a9409840974084a787a3a471a051a341
private theorem box27686_13_gram887_checked : box27686_13_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram886_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram887_run (by decide +kernel)

private def box27686_13_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram886_right.bind (run row27686Orientation.signs 32 0xa39696a563a5a96595a3a693a983a38295628261a651632192a032a0a94086b996b861a596a392a390a39873a2738273527321739671a651a62186217621632132a0a940974091a561a5a2738273217376a2a62132a061a5a67587a375a390a370a38793a98398739573a273217363725371a3414031a62132a0a940974043a761a5a67587a375a390a38793a983a27392732173a0735371a341403132a0a9409840974084a743a787a375a370a38493a273a073a471a051a34132a09840))).map Grid.toRows)
private def box27686_13_gram888_run0 : Option (Grid 12) := box27686_13_gram888_run0Rows.map Grid.ofRows
private theorem box27686_13_gram888_run0_eq : (box27686_13_gram886_right.bind (run row27686Orientation.signs 32 0xa39696a563a5a96595a3a693a983a38295628261a651632192a032a0a94086b996b861a596a392a390a39873a2738273527321739671a651a62186217621632132a0a940974091a561a5a2738273217376a2a62132a061a5a67587a375a390a370a38793a98398739573a273217363725371a3414031a62132a0a940974043a761a5a67587a375a390a38793a983a27392732173a0735371a341403132a0a9409840974084a743a787a375a370a38493a273a073a471a051a34132a09840)) = box27686_13_gram888_run0 := by decide +kernel

private def box27686_13_gram888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram888_run0.bind (run row27686Orientation.signs 32 0xa39696a563a5a96595a3a693a983a38295628261a651632192a032a0a94086b996b861a596a392a390a39873a2738273527321739671a651a62186217621632132a0a940974091a561a5a2738273217376a2a62132a061a5a67587a375a390a370a38793a98398739573a273217363725371a3414031a62132a0a9409740))).map Grid.toRows)
private def box27686_13_gram888_run32 : Option (Grid 12) := box27686_13_gram888_run32Rows.map Grid.ofRows
private theorem box27686_13_gram888_run32_eq : (box27686_13_gram888_run0.bind (run row27686Orientation.signs 32 0xa39696a563a5a96595a3a693a983a38295628261a651632192a032a0a94086b996b861a596a392a390a39873a2738273527321739671a651a62186217621632132a0a940974091a561a5a2738273217376a2a62132a061a5a67587a375a390a370a38793a98398739573a273217363725371a3414031a62132a0a9409740)) = box27686_13_gram888_run32 := by decide +kernel

private def box27686_13_gram888_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram888_run32.bind (run row27686Orientation.signs 31 0xa39696a563a5a96595a3a693a983a38295628261a651632192a032a0a94086b996b861a596a392a390a39873a2738273527321739671a651a62186217621))).map Grid.toRows)
private def box27686_13_gram888_run64 : Option (Grid 12) := box27686_13_gram888_run64Rows.map Grid.ofRows
private theorem box27686_13_gram888_run64_eq : (box27686_13_gram888_run32.bind (run row27686Orientation.signs 31 0xa39696a563a5a96595a3a693a983a38295628261a651632192a032a0a94086b996b861a596a392a390a39873a2738273527321739671a651a62186217621)) = box27686_13_gram888_run64 := by decide +kernel

private theorem box27686_13_gram888_run : box27686_13_gram886_right.bind (run row27686Orientation.signs 95 0xa39696a563a5a96595a3a693a983a38295628261a651632192a032a0a94086b996b861a596a392a390a39873a2738273527321739671a651a62186217621632132a0a940974091a561a5a2738273217376a2a62132a061a5a67587a375a390a370a38793a98398739573a273217363725371a3414031a62132a0a940974043a761a5a67587a375a390a38793a983a27392732173a0735371a341403132a0a9409840974084a743a787a375a370a38493a273a073a471a051a34132a09840) = box27686_13_gram888_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0xa39696a563a5a96595a3a693a983a38295628261a651632192a032a0a94086b996b861a596a392a390a39873a2738273527321739671a651a62186217621632132a0a940974091a561a5a2738273217376a2a62132a061a5a67587a375a390a370a38793a98398739573a273217363725371a3414031a62132a0a940974043a761a5a67587a375a390a38793a983a27392732173a0735371a341403132a0a9409840974084a743a787a375a370a38493a273a073a471a051a34132a09840 box27686_13_gram888_run0_eq (run_from_eq row27686Orientation.signs 32 31 0xa39696a563a5a96595a3a693a983a38295628261a651632192a032a0a94086b996b861a596a392a390a39873a2738273527321739671a651a62186217621632132a0a940974091a561a5a2738273217376a2a62132a061a5a67587a375a390a370a38793a98398739573a273217363725371a3414031a62132a0a9409740 box27686_13_gram888_run32_eq (box27686_13_gram888_run64_eq))

def box27686_13_gram888 : Tree 12 := .close 95 0xa39696a563a5a96595a3a693a983a38295628261a651632192a032a0a94086b996b861a596a392a390a39873a2738273527321739671a651a62186217621632132a0a940974091a561a5a2738273217376a2a62132a061a5a67587a375a390a370a38793a98398739573a273217363725371a3414031a62132a0a940974043a761a5a67587a375a390a38793a983a27392732173a0735371a341403132a0a9409840974084a743a787a375a370a38493a273a073a471a051a34132a09840
private theorem box27686_13_gram888_checked : box27686_13_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram886_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram888_run (by decide +kernel)

def box27686_13_gram886 : Tree 12 := .split 28 0xa273807332a08493a27332a098408493a27332a09840a27332a08493a27332a084a798a387a3a273a34140313270a940a073807343717031 1 10 (148321177565173) box27686_13_gram887 box27686_13_gram888
private theorem box27686_13_gram886_checked : box27686_13_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram885_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram886_run box27686_13_gram886_left_eq box27686_13_gram886_right_eq box27686_13_gram887_checked box27686_13_gram888_checked

private def box27686_13_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram885_right.bind (run row27686Orientation.signs 29 0x8493a27332a098408493a27332a0a27332a0a27332a0a27332a0a273917384a080735431403132a084a787a3a273a07363714371327175317031))).map Grid.toRows)
private def box27686_13_gram889_run0 : Option (Grid 12) := box27686_13_gram889_run0Rows.map Grid.ofRows
private theorem box27686_13_gram889_run0_eq : (box27686_13_gram885_right.bind (run row27686Orientation.signs 29 0x8493a27332a098408493a27332a0a27332a0a27332a0a27332a0a273917384a080735431403132a084a787a3a273a07363714371327175317031)) = box27686_13_gram889_run0 := by decide +kernel

private theorem box27686_13_gram889_run : box27686_13_gram885_right.bind (run row27686Orientation.signs 29 0x8493a27332a098408493a27332a0a27332a0a27332a0a27332a0a273917384a080735431403132a084a787a3a273a07363714371327175317031) = box27686_13_gram889_run0 :=
  box27686_13_gram889_run0_eq

private def box27686_13_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram889_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram889_left : Option (Grid 12) := box27686_13_gram889_leftRows.map Grid.ofRows
private theorem box27686_13_gram889_left_eq : splitChild? row27686Orientation.signs box27686_13_gram889_run0 0 0 1 10 (148321177565173) false = box27686_13_gram889_left := by decide +kernel

private def box27686_13_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram889_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram889_right : Option (Grid 12) := box27686_13_gram889_rightRows.map Grid.ofRows
private theorem box27686_13_gram889_right_eq : splitChild? row27686Orientation.signs box27686_13_gram889_run0 0 0 1 10 (148321177565173) true = box27686_13_gram889_right := by decide +kernel

private def box27686_13_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram889_left.bind (run row27686Orientation.signs 24 0x93a898a3a983a341a94043a79873a073a490974087a390a3a983a341403198a0a9404351a98354a1a471a051a3419840))).map Grid.toRows)
private def box27686_13_gram890_run0 : Option (Grid 12) := box27686_13_gram890_run0Rows.map Grid.ofRows
private theorem box27686_13_gram890_run0_eq : (box27686_13_gram889_left.bind (run row27686Orientation.signs 24 0x93a898a3a983a341a94043a79873a073a490974087a390a3a983a341403198a0a9404351a98354a1a471a051a3419840)) = box27686_13_gram890_run0 := by decide +kernel

private theorem box27686_13_gram890_run : box27686_13_gram889_left.bind (run row27686Orientation.signs 24 0x93a898a3a983a341a94043a79873a073a490974087a390a3a983a341403198a0a9404351a98354a1a471a051a3419840) = box27686_13_gram890_run0 :=
  box27686_13_gram890_run0_eq

def box27686_13_gram890 : Tree 12 := .close 24 0x93a898a3a983a341a94043a79873a073a490974087a390a3a983a341403198a0a9404351a98354a1a471a051a3419840
private theorem box27686_13_gram890_checked : box27686_13_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram889_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram890_run (by decide +kernel)

private def box27686_13_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram889_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739673967186217621632132a0974061a587a390a38193a9839873a2738273217376a24031a62132a0a940974043a791a561a5a675a37587a375a390a370a38793a9839573a2732173a0735371a451a34154314031a62132a0a940974043a761a5a67575a370a3a273217353714351a341403132a0984084a7437587a38493a273637275a154a1a471a051a34132a09840))).map Grid.toRows)
private def box27686_13_gram891_run0 : Option (Grid 12) := box27686_13_gram891_run0Rows.map Grid.ofRows
private theorem box27686_13_gram891_run0_eq : (box27686_13_gram889_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739673967186217621632132a0974061a587a390a38193a9839873a2738273217376a24031a62132a0a940974043a791a561a5a675a37587a375a390a370a38793a9839573a2732173a0735371a451a34154314031a62132a0a940974043a761a5a67575a370a3a273217353714351a341403132a0984084a7437587a38493a273637275a154a1a471a051a34132a09840)) = box27686_13_gram891_run0 := by decide +kernel

private def box27686_13_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram891_run0.bind (run row27686Orientation.signs 32 0x86b996b898b698739673967186217621632132a0974061a587a390a38193a9839873a2738273217376a24031a62132a0a940974043a791a561a5a675a37587a375a390a370a38793a9839573a2732173a0735371a451a341))).map Grid.toRows)
private def box27686_13_gram891_run32 : Option (Grid 12) := box27686_13_gram891_run32Rows.map Grid.ofRows
private theorem box27686_13_gram891_run32_eq : (box27686_13_gram891_run0.bind (run row27686Orientation.signs 32 0x86b996b898b698739673967186217621632132a0974061a587a390a38193a9839873a2738273217376a24031a62132a0a940974043a791a561a5a675a37587a375a390a370a38793a9839573a2732173a0735371a451a341)) = box27686_13_gram891_run32 := by decide +kernel

private def box27686_13_gram891_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram891_run32.bind (run row27686Orientation.signs 12 0x86b996b898b698739673967186217621632132a0974061a5))).map Grid.toRows)
private def box27686_13_gram891_run64 : Option (Grid 12) := box27686_13_gram891_run64Rows.map Grid.ofRows
private theorem box27686_13_gram891_run64_eq : (box27686_13_gram891_run32.bind (run row27686Orientation.signs 12 0x86b996b898b698739673967186217621632132a0974061a5)) = box27686_13_gram891_run64 := by decide +kernel

private theorem box27686_13_gram891_run : box27686_13_gram889_right.bind (run row27686Orientation.signs 76 0x86b996b898b698739673967186217621632132a0974061a587a390a38193a9839873a2738273217376a24031a62132a0a940974043a791a561a5a675a37587a375a390a370a38793a9839573a2732173a0735371a451a34154314031a62132a0a940974043a761a5a67575a370a3a273217353714351a341403132a0984084a7437587a38493a273637275a154a1a471a051a34132a09840) = box27686_13_gram891_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x86b996b898b698739673967186217621632132a0974061a587a390a38193a9839873a2738273217376a24031a62132a0a940974043a791a561a5a675a37587a375a390a370a38793a9839573a2732173a0735371a451a34154314031a62132a0a940974043a761a5a67575a370a3a273217353714351a341403132a0984084a7437587a38493a273637275a154a1a471a051a34132a09840 box27686_13_gram891_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x86b996b898b698739673967186217621632132a0974061a587a390a38193a9839873a2738273217376a24031a62132a0a940974043a791a561a5a675a37587a375a390a370a38793a9839573a2732173a0735371a451a341 box27686_13_gram891_run32_eq (box27686_13_gram891_run64_eq))

def box27686_13_gram891 : Tree 12 := .close 76 0x86b996b898b698739673967186217621632132a0974061a587a390a38193a9839873a2738273217376a24031a62132a0a940974043a791a561a5a675a37587a375a390a370a38793a9839573a2732173a0735371a451a34154314031a62132a0a940974043a761a5a67575a370a3a273217353714351a341403132a0984084a7437587a38493a273637275a154a1a471a051a34132a09840
private theorem box27686_13_gram891_checked : box27686_13_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram889_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram891_run (by decide +kernel)

def box27686_13_gram889 : Tree 12 := .split 29 0x8493a27332a098408493a27332a0a27332a0a27332a0a27332a0a273917384a080735431403132a084a787a3a273a07363714371327175317031 1 10 (148321177565173) box27686_13_gram890 box27686_13_gram891
private theorem box27686_13_gram889_checked : box27686_13_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram885_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram889_run box27686_13_gram889_left_eq box27686_13_gram889_right_eq box27686_13_gram890_checked box27686_13_gram891_checked

def box27686_13_gram885 : Tree 12 := .split 3 0xa341a471a051 3 7 (50635630354203) box27686_13_gram886 box27686_13_gram889
private theorem box27686_13_gram885_checked : box27686_13_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram879_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram885_run box27686_13_gram885_left_eq box27686_13_gram885_right_eq box27686_13_gram886_checked box27686_13_gram889_checked

def box27686_13_gram879 : Tree 12 := .split 12 0x50414031547143714351a94197419541917375a154716371 1 10 (136710626180799) box27686_13_gram880 box27686_13_gram885
theorem box27686_13_gram879_checked : box27686_13_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram878_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram879_run box27686_13_gram879_left_eq box27686_13_gram879_right_eq box27686_13_gram880_checked box27686_13_gram885_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
