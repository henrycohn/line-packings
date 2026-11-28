module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram533_left.bind (run row27686Orientation.signs 3 0x75a3a3715371))).map Grid.toRows)
private def box27686_23_gram534_run0 : Option (Grid 12) := box27686_23_gram534_run0Rows.map Grid.ofRows
private theorem box27686_23_gram534_run0_eq : (box27686_23_gram533_left.bind (run row27686Orientation.signs 3 0x75a3a3715371)) = box27686_23_gram534_run0 := by decide +kernel

private theorem box27686_23_gram534_run : box27686_23_gram533_left.bind (run row27686Orientation.signs 3 0x75a3a3715371) = box27686_23_gram534_run0 :=
  box27686_23_gram534_run0_eq

private def box27686_23_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram534_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram534_left : Option (Grid 12) := box27686_23_gram534_leftRows.map Grid.ofRows
private theorem box27686_23_gram534_left_eq : splitChild? row27686Orientation.signs box27686_23_gram534_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram534_left := by decide +kernel

private def box27686_23_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram534_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram534_right : Option (Grid 12) := box27686_23_gram534_rightRows.map Grid.ofRows
private theorem box27686_23_gram534_right_eq : splitChild? row27686Orientation.signs box27686_23_gram534_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram534_right := by decide +kernel

private def box27686_23_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram534_left.bind (run row27686Orientation.signs 32 0x849332105273217398402130321084932173984021303210217321303210217380916451974191402130321021738471503140312130321087a384932173a07398539543914375a1a4715471a3715371437170312130))).map Grid.toRows)
private def box27686_23_gram535_run0 : Option (Grid 12) := box27686_23_gram535_run0Rows.map Grid.ofRows
private theorem box27686_23_gram535_run0_eq : (box27686_23_gram534_left.bind (run row27686Orientation.signs 32 0x849332105273217398402130321084932173984021303210217321303210217380916451974191402130321021738471503140312130321087a384932173a07398539543914375a1a4715471a3715371437170312130)) = box27686_23_gram535_run0 := by decide +kernel

private def box27686_23_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram535_run0.bind (run row27686Orientation.signs 11 0x84933210527321739840213032108493217398402130))).map Grid.toRows)
private def box27686_23_gram535_run32 : Option (Grid 12) := box27686_23_gram535_run32Rows.map Grid.ofRows
private theorem box27686_23_gram535_run32_eq : (box27686_23_gram535_run0.bind (run row27686Orientation.signs 11 0x84933210527321739840213032108493217398402130)) = box27686_23_gram535_run32 := by decide +kernel

private theorem box27686_23_gram535_run : box27686_23_gram534_left.bind (run row27686Orientation.signs 43 0x849332105273217398402130321084932173984021303210217321303210217380916451974191402130321021738471503140312130321087a384932173a07398539543914375a1a4715471a3715371437170312130) = box27686_23_gram535_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x849332105273217398402130321084932173984021303210217321303210217380916451974191402130321021738471503140312130321087a384932173a07398539543914375a1a4715471a3715371437170312130 box27686_23_gram535_run0_eq (box27686_23_gram535_run32_eq)

private def box27686_23_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram535_run32 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram535_left : Option (Grid 12) := box27686_23_gram535_leftRows.map Grid.ofRows
private theorem box27686_23_gram535_left_eq : splitChild? row27686Orientation.signs box27686_23_gram535_run32 0 0 1 10 (128517674419536) false = box27686_23_gram535_left := by decide +kernel

private def box27686_23_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram535_run32 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram535_right : Option (Grid 12) := box27686_23_gram535_rightRows.map Grid.ofRows
private theorem box27686_23_gram535_right_eq : splitChild? row27686Orientation.signs box27686_23_gram535_run32 0 0 1 10 (128517674419536) true = box27686_23_gram535_right := by decide +kernel

private def box27686_23_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram535_left.bind (run row27686Orientation.signs 18 0x63528741849352735371a041a9409840632087a380a38493605275a1a471a371a0419840))).map Grid.toRows)
private def box27686_23_gram536_run0 : Option (Grid 12) := box27686_23_gram536_run0Rows.map Grid.ofRows
private theorem box27686_23_gram536_run0_eq : (box27686_23_gram535_left.bind (run row27686Orientation.signs 18 0x63528741849352735371a041a9409840632087a380a38493605275a1a471a371a0419840)) = box27686_23_gram536_run0 := by decide +kernel

private theorem box27686_23_gram536_run : box27686_23_gram535_left.bind (run row27686Orientation.signs 18 0x63528741849352735371a041a9409840632087a380a38493605275a1a471a371a0419840) = box27686_23_gram536_run0 :=
  box27686_23_gram536_run0_eq

private def box27686_23_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram536_run0 0 0 3 7 (-22584324645244) false).map Grid.toRows)
private def box27686_23_gram536_left : Option (Grid 12) := box27686_23_gram536_leftRows.map Grid.ofRows
private theorem box27686_23_gram536_left_eq : splitChild? row27686Orientation.signs box27686_23_gram536_run0 0 0 3 7 (-22584324645244) false = box27686_23_gram536_left := by decide +kernel

private def box27686_23_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram536_run0 0 0 3 7 (-22584324645244) true).map Grid.toRows)
private def box27686_23_gram536_right : Option (Grid 12) := box27686_23_gram536_rightRows.map Grid.ofRows
private theorem box27686_23_gram536_right_eq : splitChild? row27686Orientation.signs box27686_23_gram536_run0 0 0 3 7 (-22584324645244) true = box27686_23_gram536_right := by decide +kernel

private def box27686_23_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram536_left.bind (run row27686Orientation.signs 32 0x6431649061909650645063a960a996b863b895b661a5a67596a3b573a653635260527632504150318621321086b963b8b39861a5a675987395738273527381732173a6536352763296a15471537187413270a940974061a5a675b79487a375a390a38493a983b78398735273a653914363527632a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram537_run0 : Option (Grid 12) := box27686_23_gram537_run0Rows.map Grid.ofRows
private theorem box27686_23_gram537_run0_eq : (box27686_23_gram536_left.bind (run row27686Orientation.signs 32 0x6431649061909650645063a960a996b863b895b661a5a67596a3b573a653635260527632504150318621321086b963b8b39861a5a675987395738273527381732173a6536352763296a15471537187413270a940974061a5a675b79487a375a390a38493a983b78398735273a653914363527632a3715371437170313270)) = box27686_23_gram537_run0 := by decide +kernel

private def box27686_23_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram537_run0.bind (run row27686Orientation.signs 31 0x6431649061909650645063a960a996b863b895b661a5a67596a3b573a653635260527632504150318621321086b963b8b39861a5a6759873957382735273))).map Grid.toRows)
private def box27686_23_gram537_run32 : Option (Grid 12) := box27686_23_gram537_run32Rows.map Grid.ofRows
private theorem box27686_23_gram537_run32_eq : (box27686_23_gram537_run0.bind (run row27686Orientation.signs 31 0x6431649061909650645063a960a996b863b895b661a5a67596a3b573a653635260527632504150318621321086b963b8b39861a5a6759873957382735273)) = box27686_23_gram537_run32 := by decide +kernel

private theorem box27686_23_gram537_run : box27686_23_gram536_left.bind (run row27686Orientation.signs 63 0x6431649061909650645063a960a996b863b895b661a5a67596a3b573a653635260527632504150318621321086b963b8b39861a5a675987395738273527381732173a6536352763296a15471537187413270a940974061a5a675b79487a375a390a38493a983b78398735273a653914363527632a3715371437170313270) = box27686_23_gram537_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x6431649061909650645063a960a996b863b895b661a5a67596a3b573a653635260527632504150318621321086b963b8b39861a5a675987395738273527381732173a6536352763296a15471537187413270a940974061a5a675b79487a375a390a38493a983b78398735273a653914363527632a3715371437170313270 box27686_23_gram537_run0_eq (box27686_23_gram537_run32_eq)

def box27686_23_gram537 : Tree 12 := .close 63 0x6431649061909650645063a960a996b863b895b661a5a67596a3b573a653635260527632504150318621321086b963b8b39861a5a675987395738273527381732173a6536352763296a15471537187413270a940974061a5a675b79487a375a390a38493a983b78398735273a653914363527632a3715371437170313270
private theorem box27686_23_gram537_checked : box27686_23_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram536_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram537_run (by decide +kernel)

private def box27686_23_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram536_right.bind (run row27686Orientation.signs 32 0x6431649061906450961063a961a960a996b863b861a5a68596a38573a6536352605296a185718741504150318621321086b963b9b39861a59174978398738273527381732173a653635296a184715471537187413270a940974061a5a67587a375a390a3a983987352738173a073a65363527632a37170313270))).map Grid.toRows)
private def box27686_23_gram538_run0 : Option (Grid 12) := box27686_23_gram538_run0Rows.map Grid.ofRows
private theorem box27686_23_gram538_run0_eq : (box27686_23_gram536_right.bind (run row27686Orientation.signs 32 0x6431649061906450961063a961a960a996b863b861a5a68596a38573a6536352605296a185718741504150318621321086b963b9b39861a59174978398738273527381732173a653635296a184715471537187413270a940974061a5a67587a375a390a3a983987352738173a073a65363527632a37170313270)) = box27686_23_gram538_run0 := by decide +kernel

private def box27686_23_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram538_run0.bind (run row27686Orientation.signs 29 0x6431649061906450961063a961a960a996b863b861a5a68596a38573a6536352605296a185718741504150318621321086b963b9b39861a59174))).map Grid.toRows)
private def box27686_23_gram538_run32 : Option (Grid 12) := box27686_23_gram538_run32Rows.map Grid.ofRows
private theorem box27686_23_gram538_run32_eq : (box27686_23_gram538_run0.bind (run row27686Orientation.signs 29 0x6431649061906450961063a961a960a996b863b861a5a68596a38573a6536352605296a185718741504150318621321086b963b9b39861a59174)) = box27686_23_gram538_run32 := by decide +kernel

private theorem box27686_23_gram538_run : box27686_23_gram536_right.bind (run row27686Orientation.signs 61 0x6431649061906450961063a961a960a996b863b861a5a68596a38573a6536352605296a185718741504150318621321086b963b9b39861a59174978398738273527381732173a653635296a184715471537187413270a940974061a5a67587a375a390a3a983987352738173a073a65363527632a37170313270) = box27686_23_gram538_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x6431649061906450961063a961a960a996b863b861a5a68596a38573a6536352605296a185718741504150318621321086b963b9b39861a59174978398738273527381732173a653635296a184715471537187413270a940974061a5a67587a375a390a3a983987352738173a073a65363527632a37170313270 box27686_23_gram538_run0_eq (box27686_23_gram538_run32_eq)

def box27686_23_gram538 : Tree 12 := .close 61 0x6431649061906450961063a961a960a996b863b861a5a68596a38573a6536352605296a185718741504150318621321086b963b9b39861a59174978398738273527381732173a653635296a184715471537187413270a940974061a5a67587a375a390a3a983987352738173a073a65363527632a37170313270
private theorem box27686_23_gram538_checked : box27686_23_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram536_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram538_run (by decide +kernel)

def box27686_23_gram536 : Tree 12 := .split 18 0x63528741849352735371a041a9409840632087a380a38493605275a1a471a371a0419840 3 7 (-22584324645244) box27686_23_gram537 box27686_23_gram538
private theorem box27686_23_gram536_checked : box27686_23_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram535_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram536_run box27686_23_gram536_left_eq box27686_23_gram536_right_eq box27686_23_gram537_checked box27686_23_gram538_checked

private def box27686_23_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram535_right.bind (run row27686Orientation.signs 7 0x9840632080a3605275a1a471a041))).map Grid.toRows)
private def box27686_23_gram539_run0 : Option (Grid 12) := box27686_23_gram539_run0Rows.map Grid.ofRows
private theorem box27686_23_gram539_run0_eq : (box27686_23_gram535_right.bind (run row27686Orientation.signs 7 0x9840632080a3605275a1a471a041)) = box27686_23_gram539_run0 := by decide +kernel

private theorem box27686_23_gram539_run : box27686_23_gram535_right.bind (run row27686Orientation.signs 7 0x9840632080a3605275a1a471a041) = box27686_23_gram539_run0 :=
  box27686_23_gram539_run0_eq

private def box27686_23_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram539_run0 0 0 3 7 (-22584324645244) false).map Grid.toRows)
private def box27686_23_gram539_left : Option (Grid 12) := box27686_23_gram539_leftRows.map Grid.ofRows
private theorem box27686_23_gram539_left_eq : splitChild? row27686Orientation.signs box27686_23_gram539_run0 0 0 3 7 (-22584324645244) false = box27686_23_gram539_left := by decide +kernel

private def box27686_23_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram539_run0 0 0 3 7 (-22584324645244) true).map Grid.toRows)
private def box27686_23_gram539_right : Option (Grid 12) := box27686_23_gram539_rightRows.map Grid.ofRows
private theorem box27686_23_gram539_right_eq : splitChild? row27686Orientation.signs box27686_23_gram539_run0 0 0 3 7 (-22584324645244) true = box27686_23_gram539_right := by decide +kernel

private def box27686_23_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram539_left.bind (run row27686Orientation.signs 32 0xa965a693a9536352321096b895b66371862186b996b8b5738273527321738621961086b961a5a6536352605296103210b39861a5a675b794b783987382735273917381732173a6536352605250415031a94097403210b3988793987395735273217390435371a04140313270974087a375a3a37143717031))).map Grid.toRows)
private def box27686_23_gram540_run0 : Option (Grid 12) := box27686_23_gram540_run0Rows.map Grid.ofRows
private theorem box27686_23_gram540_run0_eq : (box27686_23_gram539_left.bind (run row27686Orientation.signs 32 0xa965a693a9536352321096b895b66371862186b996b8b5738273527321738621961086b961a5a6536352605296103210b39861a5a675b794b783987382735273917381732173a6536352605250415031a94097403210b3988793987395735273217390435371a04140313270974087a375a3a37143717031)) = box27686_23_gram540_run0 := by decide +kernel

private def box27686_23_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram540_run0.bind (run row27686Orientation.signs 28 0xa965a693a9536352321096b895b66371862186b996b8b5738273527321738621961086b961a5a6536352605296103210b39861a5a675b794))).map Grid.toRows)
private def box27686_23_gram540_run32 : Option (Grid 12) := box27686_23_gram540_run32Rows.map Grid.ofRows
private theorem box27686_23_gram540_run32_eq : (box27686_23_gram540_run0.bind (run row27686Orientation.signs 28 0xa965a693a9536352321096b895b66371862186b996b8b5738273527321738621961086b961a5a6536352605296103210b39861a5a675b794)) = box27686_23_gram540_run32 := by decide +kernel

private theorem box27686_23_gram540_run : box27686_23_gram539_left.bind (run row27686Orientation.signs 60 0xa965a693a9536352321096b895b66371862186b996b8b5738273527321738621961086b961a5a6536352605296103210b39861a5a675b794b783987382735273917381732173a6536352605250415031a94097403210b3988793987395735273217390435371a04140313270974087a375a3a37143717031) = box27686_23_gram540_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xa965a693a9536352321096b895b66371862186b996b8b5738273527321738621961086b961a5a6536352605296103210b39861a5a675b794b783987382735273917381732173a6536352605250415031a94097403210b3988793987395735273217390435371a04140313270974087a375a3a37143717031 box27686_23_gram540_run0_eq (box27686_23_gram540_run32_eq)

def box27686_23_gram540 : Tree 12 := .close 60 0xa965a693a9536352321096b895b66371862186b996b8b5738273527321738621961086b961a5a6536352605296103210b39861a5a675b794b783987382735273917381732173a6536352605250415031a94097403210b3988793987395735273217390435371a04140313270974087a375a3a37143717031
private theorem box27686_23_gram540_checked : box27686_23_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram539_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram540_run (by decide +kernel)

private def box27686_23_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram539_right.bind (run row27686Orientation.signs 28 0x605261a5a67552732173763232102173a653635232102173503132108493987352732173537197313270a940974087a375a3a073a3717031))).map Grid.toRows)
private def box27686_23_gram541_run0 : Option (Grid 12) := box27686_23_gram541_run0Rows.map Grid.ofRows
private theorem box27686_23_gram541_run0_eq : (box27686_23_gram539_right.bind (run row27686Orientation.signs 28 0x605261a5a67552732173763232102173a653635232102173503132108493987352732173537197313270a940974087a375a3a073a3717031)) = box27686_23_gram541_run0 := by decide +kernel

private theorem box27686_23_gram541_run : box27686_23_gram539_right.bind (run row27686Orientation.signs 28 0x605261a5a67552732173763232102173a653635232102173503132108493987352732173537197313270a940974087a375a3a073a3717031) = box27686_23_gram541_run0 :=
  box27686_23_gram541_run0_eq

private def box27686_23_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram541_run0 0 0 1 7 (-88665954618454) false).map Grid.toRows)
private def box27686_23_gram541_left : Option (Grid 12) := box27686_23_gram541_leftRows.map Grid.ofRows
private theorem box27686_23_gram541_left_eq : splitChild? row27686Orientation.signs box27686_23_gram541_run0 0 0 1 7 (-88665954618454) false = box27686_23_gram541_left := by decide +kernel

private def box27686_23_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram541_run0 0 0 1 7 (-88665954618454) true).map Grid.toRows)
private def box27686_23_gram541_right : Option (Grid 12) := box27686_23_gram541_rightRows.map Grid.ofRows
private theorem box27686_23_gram541_right_eq : splitChild? row27686Orientation.signs box27686_23_gram541_run0 0 0 1 7 (-88665954618454) true = box27686_23_gram541_right := by decide +kernel

private def box27686_23_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram541_left.bind (run row27686Orientation.signs 32 0x429696a564a5a695a685926592a3a6939673957385737692956263528571547153718741962186213270a9409740914086b942a761a587a396a375a392a390a38493a983a2738273527381732173a073a6539143635275a1a471a3716371537143718741703196103210))).map Grid.toRows)
private def box27686_23_gram542_run0 : Option (Grid 12) := box27686_23_gram542_run0Rows.map Grid.ofRows
private theorem box27686_23_gram542_run0_eq : (box27686_23_gram541_left.bind (run row27686Orientation.signs 32 0x429696a564a5a695a685926592a3a6939673957385737692956263528571547153718741962186213270a9409740914086b942a761a587a396a375a392a390a38493a983a2738273527381732173a073a6539143635275a1a471a3716371537143718741703196103210)) = box27686_23_gram542_run0 := by decide +kernel

private def box27686_23_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram542_run0.bind (run row27686Orientation.signs 21 0x429696a564a5a695a685926592a3a6939673957385737692956263528571547153718741962186213270))).map Grid.toRows)
private def box27686_23_gram542_run32 : Option (Grid 12) := box27686_23_gram542_run32Rows.map Grid.ofRows
private theorem box27686_23_gram542_run32_eq : (box27686_23_gram542_run0.bind (run row27686Orientation.signs 21 0x429696a564a5a695a685926592a3a6939673957385737692956263528571547153718741962186213270)) = box27686_23_gram542_run32 := by decide +kernel

private theorem box27686_23_gram542_run : box27686_23_gram541_left.bind (run row27686Orientation.signs 53 0x429696a564a5a695a685926592a3a6939673957385737692956263528571547153718741962186213270a9409740914086b942a761a587a396a375a392a390a38493a983a2738273527381732173a073a6539143635275a1a471a3716371537143718741703196103210) = box27686_23_gram542_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x429696a564a5a695a685926592a3a6939673957385737692956263528571547153718741962186213270a9409740914086b942a761a587a396a375a392a390a38493a983a2738273527381732173a073a6539143635275a1a471a3716371537143718741703196103210 box27686_23_gram542_run0_eq (box27686_23_gram542_run32_eq)

def box27686_23_gram542 : Tree 12 := .close 53 0x429696a564a5a695a685926592a3a6939673957385737692956263528571547153718741962186213270a9409740914086b942a761a587a396a375a392a390a38493a983a2738273527381732173a073a6539143635275a1a471a3716371537143718741703196103210
private theorem box27686_23_gram542_checked : box27686_23_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram541_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram542_run (by decide +kernel)

private def box27686_23_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram541_right.bind (run row27686Orientation.signs 21 0x529696a5a6939573635253719731327097409140961075a392a390a3a983a273527375a1a37163717031))).map Grid.toRows)
private def box27686_23_gram543_run0 : Option (Grid 12) := box27686_23_gram543_run0Rows.map Grid.ofRows
private theorem box27686_23_gram543_run0_eq : (box27686_23_gram541_right.bind (run row27686Orientation.signs 21 0x529696a5a6939573635253719731327097409140961075a392a390a3a983a273527375a1a37163717031)) = box27686_23_gram543_run0 := by decide +kernel

private theorem box27686_23_gram543_run : box27686_23_gram541_right.bind (run row27686Orientation.signs 21 0x529696a5a6939573635253719731327097409140961075a392a390a3a983a273527375a1a37163717031) = box27686_23_gram543_run0 :=
  box27686_23_gram543_run0_eq

def box27686_23_gram543 : Tree 12 := .close 21 0x529696a5a6939573635253719731327097409140961075a392a390a3a983a273527375a1a37163717031
private theorem box27686_23_gram543_checked : box27686_23_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram541_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram543_run (by decide +kernel)

def box27686_23_gram541 : Tree 12 := .split 28 0x605261a5a67552732173763232102173a653635232102173503132108493987352732173537197313270a940974087a375a3a073a3717031 1 7 (-88665954618454) box27686_23_gram542 box27686_23_gram543
private theorem box27686_23_gram541_checked : box27686_23_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram539_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram541_run box27686_23_gram541_left_eq box27686_23_gram541_right_eq box27686_23_gram542_checked box27686_23_gram543_checked

def box27686_23_gram539 : Tree 12 := .split 7 0x9840632080a3605275a1a471a041 3 7 (-22584324645244) box27686_23_gram540 box27686_23_gram541
private theorem box27686_23_gram539_checked : box27686_23_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram535_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram539_run box27686_23_gram539_left_eq box27686_23_gram539_right_eq box27686_23_gram540_checked box27686_23_gram541_checked

def box27686_23_gram535 : Tree 12 := .split 43 0x849332105273217398402130321084932173984021303210217321303210217380916451974191402130321021738471503140312130321087a384932173a07398539543914375a1a4715471a3715371437170312130 1 10 (128517674419536) box27686_23_gram536 box27686_23_gram539
private theorem box27686_23_gram535_checked : box27686_23_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram534_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram535_run box27686_23_gram535_left_eq box27686_23_gram535_right_eq box27686_23_gram536_checked box27686_23_gram539_checked

private def box27686_23_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram534_right.bind (run row27686Orientation.signs 19 0x84932173213032102173213063203210217398314031213032102173a0739143437170312130))).map Grid.toRows)
private def box27686_23_gram544_run0 : Option (Grid 12) := box27686_23_gram544_run0Rows.map Grid.ofRows
private theorem box27686_23_gram544_run0_eq : (box27686_23_gram534_right.bind (run row27686Orientation.signs 19 0x84932173213032102173213063203210217398314031213032102173a0739143437170312130)) = box27686_23_gram544_run0 := by decide +kernel

private theorem box27686_23_gram544_run : box27686_23_gram534_right.bind (run row27686Orientation.signs 19 0x84932173213032102173213063203210217398314031213032102173a0739143437170312130) = box27686_23_gram544_run0 :=
  box27686_23_gram544_run0_eq

private def box27686_23_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram544_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram544_left : Option (Grid 12) := box27686_23_gram544_leftRows.map Grid.ofRows
private theorem box27686_23_gram544_left_eq : splitChild? row27686Orientation.signs box27686_23_gram544_run0 0 0 1 10 (128517674419536) false = box27686_23_gram544_left := by decide +kernel

private def box27686_23_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram544_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram544_right : Option (Grid 12) := box27686_23_gram544_rightRows.map Grid.ofRows
private theorem box27686_23_gram544_right_eq : splitChild? row27686Orientation.signs box27686_23_gram544_run0 0 0 1 10 (128517674419536) true = box27686_23_gram544_right := by decide +kernel

private def box27686_23_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram544_left.bind (run row27686Orientation.signs 32 0x98408493a67576329840961061a5a653635260525031a9402130321080a35273217384715371a0412130321087a375a32173807387a175a1a471a37121303210))).map Grid.toRows)
private def box27686_23_gram545_run0 : Option (Grid 12) := box27686_23_gram545_run0Rows.map Grid.ofRows
private theorem box27686_23_gram545_run0_eq : (box27686_23_gram544_left.bind (run row27686Orientation.signs 32 0x98408493a67576329840961061a5a653635260525031a9402130321080a35273217384715371a0412130321087a375a32173807387a175a1a471a37121303210)) = box27686_23_gram545_run0 := by decide +kernel

private theorem box27686_23_gram545_run : box27686_23_gram544_left.bind (run row27686Orientation.signs 32 0x98408493a67576329840961061a5a653635260525031a9402130321080a35273217384715371a0412130321087a375a32173807387a175a1a471a37121303210) = box27686_23_gram545_run0 :=
  box27686_23_gram545_run0_eq

private def box27686_23_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram545_run0 0 0 3 7 (-22584324645244) false).map Grid.toRows)
private def box27686_23_gram545_left : Option (Grid 12) := box27686_23_gram545_leftRows.map Grid.ofRows
private theorem box27686_23_gram545_left_eq : splitChild? row27686Orientation.signs box27686_23_gram545_run0 0 0 3 7 (-22584324645244) false = box27686_23_gram545_left := by decide +kernel

private def box27686_23_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram545_run0 0 0 3 7 (-22584324645244) true).map Grid.toRows)
private def box27686_23_gram545_right : Option (Grid 12) := box27686_23_gram545_rightRows.map Grid.ofRows
private theorem box27686_23_gram545_right_eq : splitChild? row27686Orientation.signs box27686_23_gram545_run0 0 0 3 7 (-22584324645244) true = box27686_23_gram545_right := by decide +kernel

private def box27686_23_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram545_left.bind (run row27686Orientation.signs 32 0x9265957492a3a2735273975395629610321096b898b661a596a392a3a693a98398736072635260527032974150415031a621862176216321a940984091402130321086b961a596a3a693a983a2738273527321738073765390436352847154715371a0414031a6216321a940984021309610321061a587a375a38493a27352732173a0738073a6539143904363527032a371537143717031))).map Grid.toRows)
private def box27686_23_gram546_run0 : Option (Grid 12) := box27686_23_gram546_run0Rows.map Grid.ofRows
private theorem box27686_23_gram546_run0_eq : (box27686_23_gram545_left.bind (run row27686Orientation.signs 32 0x9265957492a3a2735273975395629610321096b898b661a596a392a3a693a98398736072635260527032974150415031a621862176216321a940984091402130321086b961a596a3a693a983a2738273527321738073765390436352847154715371a0414031a6216321a940984021309610321061a587a375a38493a27352732173a0738073a6539143904363527032a371537143717031)) = box27686_23_gram546_run0 := by decide +kernel

private def box27686_23_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram546_run0.bind (run row27686Orientation.signs 32 0x9265957492a3a2735273975395629610321096b898b661a596a392a3a693a98398736072635260527032974150415031a621862176216321a940984091402130321086b961a596a3a693a983a27382735273217380737653))).map Grid.toRows)
private def box27686_23_gram546_run32 : Option (Grid 12) := box27686_23_gram546_run32Rows.map Grid.ofRows
private theorem box27686_23_gram546_run32_eq : (box27686_23_gram546_run0.bind (run row27686Orientation.signs 32 0x9265957492a3a2735273975395629610321096b898b661a596a392a3a693a98398736072635260527032974150415031a621862176216321a940984091402130321086b961a596a3a693a983a27382735273217380737653)) = box27686_23_gram546_run32 := by decide +kernel

private def box27686_23_gram546_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram546_run32.bind (run row27686Orientation.signs 12 0x9265957492a3a2735273975395629610321096b898b661a5))).map Grid.toRows)
private def box27686_23_gram546_run64 : Option (Grid 12) := box27686_23_gram546_run64Rows.map Grid.ofRows
private theorem box27686_23_gram546_run64_eq : (box27686_23_gram546_run32.bind (run row27686Orientation.signs 12 0x9265957492a3a2735273975395629610321096b898b661a5)) = box27686_23_gram546_run64 := by decide +kernel

private theorem box27686_23_gram546_run : box27686_23_gram545_left.bind (run row27686Orientation.signs 76 0x9265957492a3a2735273975395629610321096b898b661a596a392a3a693a98398736072635260527032974150415031a621862176216321a940984091402130321086b961a596a3a693a983a2738273527321738073765390436352847154715371a0414031a6216321a940984021309610321061a587a375a38493a27352732173a0738073a6539143904363527032a371537143717031) = box27686_23_gram546_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x9265957492a3a2735273975395629610321096b898b661a596a392a3a693a98398736072635260527032974150415031a621862176216321a940984091402130321086b961a596a3a693a983a2738273527321738073765390436352847154715371a0414031a6216321a940984021309610321061a587a375a38493a27352732173a0738073a6539143904363527032a371537143717031 box27686_23_gram546_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x9265957492a3a2735273975395629610321096b898b661a596a392a3a693a98398736072635260527032974150415031a621862176216321a940984091402130321086b961a596a3a693a983a27382735273217380737653 box27686_23_gram546_run32_eq (box27686_23_gram546_run64_eq))

def box27686_23_gram546 : Tree 12 := .close 76 0x9265957492a3a2735273975395629610321096b898b661a596a392a3a693a98398736072635260527032974150415031a621862176216321a940984091402130321086b961a596a3a693a983a2738273527321738073765390436352847154715371a0414031a6216321a940984021309610321061a587a375a38493a27352732173a0738073a6539143904363527032a371537143717031
private theorem box27686_23_gram546_checked : box27686_23_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram545_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram546_run (by decide +kernel)

private def box27686_23_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram545_right.bind (run row27686Orientation.signs 32 0x604164906190645060a996b898b664a596a390a3a693a9839873635260529741504197315031a6218621984091402130321086b961a596a390a3a6938493a983a2738273527381732173635254715371a940984021303210a67587a396a375a390a380a3a98352732173a073a3716371))).map Grid.toRows)
private def box27686_23_gram547_run0 : Option (Grid 12) := box27686_23_gram547_run0Rows.map Grid.ofRows
private theorem box27686_23_gram547_run0_eq : (box27686_23_gram545_right.bind (run row27686Orientation.signs 32 0x604164906190645060a996b898b664a596a390a3a693a9839873635260529741504197315031a6218621984091402130321086b961a596a390a3a6938493a983a2738273527381732173635254715371a940984021303210a67587a396a375a390a380a3a98352732173a073a3716371)) = box27686_23_gram547_run0 := by decide +kernel

private def box27686_23_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram547_run0.bind (run row27686Orientation.signs 24 0x604164906190645060a996b898b664a596a390a3a693a9839873635260529741504197315031a6218621984091402130))).map Grid.toRows)
private def box27686_23_gram547_run32 : Option (Grid 12) := box27686_23_gram547_run32Rows.map Grid.ofRows
private theorem box27686_23_gram547_run32_eq : (box27686_23_gram547_run0.bind (run row27686Orientation.signs 24 0x604164906190645060a996b898b664a596a390a3a693a9839873635260529741504197315031a6218621984091402130)) = box27686_23_gram547_run32 := by decide +kernel

private theorem box27686_23_gram547_run : box27686_23_gram545_right.bind (run row27686Orientation.signs 56 0x604164906190645060a996b898b664a596a390a3a693a9839873635260529741504197315031a6218621984091402130321086b961a596a390a3a6938493a983a2738273527381732173635254715371a940984021303210a67587a396a375a390a380a3a98352732173a073a3716371) = box27686_23_gram547_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x604164906190645060a996b898b664a596a390a3a693a9839873635260529741504197315031a6218621984091402130321086b961a596a390a3a6938493a983a2738273527381732173635254715371a940984021303210a67587a396a375a390a380a3a98352732173a073a3716371 box27686_23_gram547_run0_eq (box27686_23_gram547_run32_eq)

def box27686_23_gram547 : Tree 12 := .close 56 0x604164906190645060a996b898b664a596a390a3a693a9839873635260529741504197315031a6218621984091402130321086b961a596a390a3a6938493a983a2738273527381732173635254715371a940984021303210a67587a396a375a390a380a3a98352732173a073a3716371
private theorem box27686_23_gram547_checked : box27686_23_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram545_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram547_run (by decide +kernel)

def box27686_23_gram545 : Tree 12 := .split 32 0x98408493a67576329840961061a5a653635260525031a9402130321080a35273217384715371a0412130321087a375a32173807387a175a1a471a37121303210 3 7 (-22584324645244) box27686_23_gram546 box27686_23_gram547
private theorem box27686_23_gram545_checked : box27686_23_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram544_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram545_run box27686_23_gram545_left_eq box27686_23_gram545_right_eq box27686_23_gram546_checked box27686_23_gram547_checked

private def box27686_23_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram544_right.bind (run row27686Orientation.signs 32 0x86b9961061a5a693a9409840961061a590a38493a940984090a3635260526321a9403210957490a3849352732173a6536352974150415031a94098402130321080a352732173847154715371a0412130321087a32173807387a175a1a471a37121303210))).map Grid.toRows)
private def box27686_23_gram548_run0 : Option (Grid 12) := box27686_23_gram548_run0Rows.map Grid.ofRows
private theorem box27686_23_gram548_run0_eq : (box27686_23_gram544_right.bind (run row27686Orientation.signs 32 0x86b9961061a5a693a9409840961061a590a38493a940984090a3635260526321a9403210957490a3849352732173a6536352974150415031a94098402130321080a352732173847154715371a0412130321087a32173807387a175a1a471a37121303210)) = box27686_23_gram548_run0 := by decide +kernel

private def box27686_23_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram548_run0.bind (run row27686Orientation.signs 18 0x86b9961061a5a693a9409840961061a590a38493a940984090a3635260526321a9403210))).map Grid.toRows)
private def box27686_23_gram548_run32 : Option (Grid 12) := box27686_23_gram548_run32Rows.map Grid.ofRows
private theorem box27686_23_gram548_run32_eq : (box27686_23_gram548_run0.bind (run row27686Orientation.signs 18 0x86b9961061a5a693a9409840961061a590a38493a940984090a3635260526321a9403210)) = box27686_23_gram548_run32 := by decide +kernel

private theorem box27686_23_gram548_run : box27686_23_gram544_right.bind (run row27686Orientation.signs 50 0x86b9961061a5a693a9409840961061a590a38493a940984090a3635260526321a9403210957490a3849352732173a6536352974150415031a94098402130321080a352732173847154715371a0412130321087a32173807387a175a1a471a37121303210) = box27686_23_gram548_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86b9961061a5a693a9409840961061a590a38493a940984090a3635260526321a9403210957490a3849352732173a6536352974150415031a94098402130321080a352732173847154715371a0412130321087a32173807387a175a1a471a37121303210 box27686_23_gram548_run0_eq (box27686_23_gram548_run32_eq)

private def box27686_23_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram548_run32 0 0 3 7 (-22584324645244) false).map Grid.toRows)
private def box27686_23_gram548_left : Option (Grid 12) := box27686_23_gram548_leftRows.map Grid.ofRows
private theorem box27686_23_gram548_left_eq : splitChild? row27686Orientation.signs box27686_23_gram548_run32 0 0 3 7 (-22584324645244) false = box27686_23_gram548_left := by decide +kernel

private def box27686_23_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram548_run32 0 0 3 7 (-22584324645244) true).map Grid.toRows)
private def box27686_23_gram548_right : Option (Grid 12) := box27686_23_gram548_rightRows.map Grid.ofRows
private theorem box27686_23_gram548_right_eq : splitChild? row27686Orientation.signs box27686_23_gram548_run32 0 0 3 7 (-22584324645244) true = box27686_23_gram548_right := by decide +kernel

private def box27686_23_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram548_left.bind (run row27686Orientation.signs 30 0x92659574975395629261961061a575a392a3a693a273527390436072635260527621a9402130321052732173a073507376539143a371537143717031))).map Grid.toRows)
private def box27686_23_gram549_run0 : Option (Grid 12) := box27686_23_gram549_run0Rows.map Grid.ofRows
private theorem box27686_23_gram549_run0_eq : (box27686_23_gram548_left.bind (run row27686Orientation.signs 30 0x92659574975395629261961061a575a392a3a693a273527390436072635260527621a9402130321052732173a073507376539143a371537143717031)) = box27686_23_gram549_run0 := by decide +kernel

private theorem box27686_23_gram549_run : box27686_23_gram548_left.bind (run row27686Orientation.signs 30 0x92659574975395629261961061a575a392a3a693a273527390436072635260527621a9402130321052732173a073507376539143a371537143717031) = box27686_23_gram549_run0 :=
  box27686_23_gram549_run0_eq

def box27686_23_gram549 : Tree 12 := .close 30 0x92659574975395629261961061a575a392a3a693a273527390436072635260527621a9402130321052732173a073507376539143a371537143717031
private theorem box27686_23_gram549_checked : box27686_23_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram548_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram549_run (by decide +kernel)

private def box27686_23_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram548_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b69873a9539753956263529731a6218621984021309610321086b998b661a592a390a3a6938493a2738273527381732173807360726352605282a186217621a940984021309610321061a587a3a693a273827352732173a07380737653a3717031))).map Grid.toRows)
private def box27686_23_gram550_run0 : Option (Grid 12) := box27686_23_gram550_run0Rows.map Grid.ofRows
private theorem box27686_23_gram550_run0_eq : (box27686_23_gram548_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b69873a9539753956263529731a6218621984021309610321086b998b661a592a390a3a6938493a2738273527381732173807360726352605282a186217621a940984021309610321061a587a3a693a273827352732173a07380737653a3717031)) = box27686_23_gram550_run0 := by decide +kernel

private def box27686_23_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram550_run0.bind (run row27686Orientation.signs 21 0x63a996b863b8b39898b69873a9539753956263529731a6218621984021309610321086b998b661a592a3))).map Grid.toRows)
private def box27686_23_gram550_run32 : Option (Grid 12) := box27686_23_gram550_run32Rows.map Grid.ofRows
private theorem box27686_23_gram550_run32_eq : (box27686_23_gram550_run0.bind (run row27686Orientation.signs 21 0x63a996b863b8b39898b69873a9539753956263529731a6218621984021309610321086b998b661a592a3)) = box27686_23_gram550_run32 := by decide +kernel

private theorem box27686_23_gram550_run : box27686_23_gram548_right.bind (run row27686Orientation.signs 53 0x63a996b863b8b39898b69873a9539753956263529731a6218621984021309610321086b998b661a592a390a3a6938493a2738273527381732173807360726352605282a186217621a940984021309610321061a587a3a693a273827352732173a07380737653a3717031) = box27686_23_gram550_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63a996b863b8b39898b69873a9539753956263529731a6218621984021309610321086b998b661a592a390a3a6938493a2738273527381732173807360726352605282a186217621a940984021309610321061a587a3a693a273827352732173a07380737653a3717031 box27686_23_gram550_run0_eq (box27686_23_gram550_run32_eq)

def box27686_23_gram550 : Tree 12 := .close 53 0x63a996b863b8b39898b69873a9539753956263529731a6218621984021309610321086b998b661a592a390a3a6938493a2738273527381732173807360726352605282a186217621a940984021309610321061a587a3a693a273827352732173a07380737653a3717031
private theorem box27686_23_gram550_checked : box27686_23_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram548_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram550_run (by decide +kernel)

def box27686_23_gram548 : Tree 12 := .split 50 0x86b9961061a5a693a9409840961061a590a38493a940984090a3635260526321a9403210957490a3849352732173a6536352974150415031a94098402130321080a352732173847154715371a0412130321087a32173807387a175a1a471a37121303210 3 7 (-22584324645244) box27686_23_gram549 box27686_23_gram550
private theorem box27686_23_gram548_checked : box27686_23_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram544_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram548_run box27686_23_gram548_left_eq box27686_23_gram548_right_eq box27686_23_gram549_checked box27686_23_gram550_checked

def box27686_23_gram544 : Tree 12 := .split 19 0x84932173213032102173213063203210217398314031213032102173a0739143437170312130 1 10 (128517674419536) box27686_23_gram545 box27686_23_gram548
private theorem box27686_23_gram544_checked : box27686_23_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram534_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram544_run box27686_23_gram544_left_eq box27686_23_gram544_right_eq box27686_23_gram545_checked box27686_23_gram548_checked

def box27686_23_gram534 : Tree 12 := .split 3 0x75a3a3715371 1 7 (-82972851789727) box27686_23_gram535 box27686_23_gram544
theorem box27686_23_gram534_checked : box27686_23_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram533_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram534_run box27686_23_gram534_left_eq box27686_23_gram534_right_eq box27686_23_gram535_checked box27686_23_gram544_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
