module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram856_left.bind (run row27686Orientation.signs 11 0x5041403143714351a941974195419173a47154716371))).map Grid.toRows)
private def box27686_12_gram857_run0 : Option (Grid 12) := box27686_12_gram857_run0Rows.map Grid.ofRows
private theorem box27686_12_gram857_run0_eq : (box27686_12_gram856_left.bind (run row27686Orientation.signs 11 0x5041403143714351a941974195419173a47154716371)) = box27686_12_gram857_run0 := by decide +kernel

private theorem box27686_12_gram857_run : box27686_12_gram856_left.bind (run row27686Orientation.signs 11 0x5041403143714351a941974195419173a47154716371) = box27686_12_gram857_run0 :=
  box27686_12_gram857_run0_eq

private def box27686_12_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram857_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram857_left : Option (Grid 12) := box27686_12_gram857_leftRows.map Grid.ofRows
private theorem box27686_12_gram857_left_eq : splitChild? row27686Orientation.signs box27686_12_gram857_run0 0 0 1 10 (136392300865726) false = box27686_12_gram857_left := by decide +kernel

private def box27686_12_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram857_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram857_right : Option (Grid 12) := box27686_12_gram857_rightRows.map Grid.ofRows
private theorem box27686_12_gram857_right_eq : splitChild? row27686Orientation.signs box27686_12_gram857_run0 0 0 1 10 (136392300865726) true = box27686_12_gram857_right := by decide +kernel

private def box27686_12_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram857_left.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_12_gram858_run0 : Option (Grid 12) := box27686_12_gram858_run0Rows.map Grid.ofRows
private theorem box27686_12_gram858_run0_eq : (box27686_12_gram857_left.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_12_gram858_run0 := by decide +kernel

private theorem box27686_12_gram858_run : box27686_12_gram857_left.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_12_gram858_run0 :=
  box27686_12_gram858_run0_eq

private def box27686_12_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram858_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram858_left : Option (Grid 12) := box27686_12_gram858_leftRows.map Grid.ofRows
private theorem box27686_12_gram858_left_eq : splitChild? row27686Orientation.signs box27686_12_gram858_run0 0 0 3 7 (50268882868830) false = box27686_12_gram858_left := by decide +kernel

private def box27686_12_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram858_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram858_right : Option (Grid 12) := box27686_12_gram858_rightRows.map Grid.ofRows
private theorem box27686_12_gram858_right_eq : splitChild? row27686Orientation.signs box27686_12_gram858_run0 0 0 3 7 (50268882868830) true = box27686_12_gram858_right := by decide +kernel

private def box27686_12_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram858_left.bind (run row27686Orientation.signs 29 0xa981a9719731819071949174978398739173807387a18193a98397839873917391748793978398719740914087a39173a3414031974043717031))).map Grid.toRows)
private def box27686_12_gram859_run0 : Option (Grid 12) := box27686_12_gram859_run0Rows.map Grid.ofRows
private theorem box27686_12_gram859_run0_eq : (box27686_12_gram858_left.bind (run row27686Orientation.signs 29 0xa981a9719731819071949174978398739173807387a18193a98397839873917391748793978398719740914087a39173a3414031974043717031)) = box27686_12_gram859_run0 := by decide +kernel

private theorem box27686_12_gram859_run : box27686_12_gram858_left.bind (run row27686Orientation.signs 29 0xa981a9719731819071949174978398739173807387a18193a98397839873917391748793978398719740914087a39173a3414031974043717031) = box27686_12_gram859_run0 :=
  box27686_12_gram859_run0_eq

def box27686_12_gram859 : Tree 12 := .close 29 0xa981a9719731819071949174978398739173807387a18193a98397839873917391748793978398719740914087a39173a3414031974043717031
private theorem box27686_12_gram859_checked : box27686_12_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram858_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram859_run (by decide +kernel)

private def box27686_12_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram858_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_12_gram860_run0 : Option (Grid 12) := box27686_12_gram860_run0Rows.map Grid.ofRows
private theorem box27686_12_gram860_run0_eq : (box27686_12_gram858_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_12_gram860_run0 := by decide +kernel

private theorem box27686_12_gram860_run : box27686_12_gram858_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_12_gram860_run0 :=
  box27686_12_gram860_run0_eq

private def box27686_12_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram860_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram860_left : Option (Grid 12) := box27686_12_gram860_leftRows.map Grid.ofRows
private theorem box27686_12_gram860_left_eq : splitChild? row27686Orientation.signs box27686_12_gram860_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram860_left := by decide +kernel

private def box27686_12_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram860_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram860_right : Option (Grid 12) := box27686_12_gram860_rightRows.map Grid.ofRows
private theorem box27686_12_gram860_right_eq : splitChild? row27686Orientation.signs box27686_12_gram860_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram860_right := by decide +kernel

private def box27686_12_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram860_left.bind (run row27686Orientation.signs 12 0xa094a983a3419870974087a3a0738073a471a37143717031))).map Grid.toRows)
private def box27686_12_gram861_run0 : Option (Grid 12) := box27686_12_gram861_run0Rows.map Grid.ofRows
private theorem box27686_12_gram861_run0_eq : (box27686_12_gram860_left.bind (run row27686Orientation.signs 12 0xa094a983a3419870974087a3a0738073a471a37143717031)) = box27686_12_gram861_run0 := by decide +kernel

private theorem box27686_12_gram861_run : box27686_12_gram860_left.bind (run row27686Orientation.signs 12 0xa094a983a3419870974087a3a0738073a471a37143717031) = box27686_12_gram861_run0 :=
  box27686_12_gram861_run0_eq

def box27686_12_gram861 : Tree 12 := .close 12 0xa094a983a3419870974087a3a0738073a471a37143717031
private theorem box27686_12_gram861_checked : box27686_12_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram860_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram861_run (by decide +kernel)

private def box27686_12_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram860_right.bind (run row27686Orientation.signs 15 0xa094a983a34198a09870a940974087a380a3a983a073a471a37143717031))).map Grid.toRows)
private def box27686_12_gram862_run0 : Option (Grid 12) := box27686_12_gram862_run0Rows.map Grid.ofRows
private theorem box27686_12_gram862_run0_eq : (box27686_12_gram860_right.bind (run row27686Orientation.signs 15 0xa094a983a34198a09870a940974087a380a3a983a073a471a37143717031)) = box27686_12_gram862_run0 := by decide +kernel

private theorem box27686_12_gram862_run : box27686_12_gram860_right.bind (run row27686Orientation.signs 15 0xa094a983a34198a09870a940974087a380a3a983a073a471a37143717031) = box27686_12_gram862_run0 :=
  box27686_12_gram862_run0_eq

def box27686_12_gram862 : Tree 12 := .close 15 0xa094a983a34198a09870a940974087a380a3a983a073a471a37143717031
private theorem box27686_12_gram862_checked : box27686_12_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram860_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram862_run (by decide +kernel)

def box27686_12_gram860 : Tree 12 := .split 1 0x87a3 1 7 (-101493843031803) box27686_12_gram861 box27686_12_gram862
private theorem box27686_12_gram860_checked : box27686_12_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram858_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram860_run box27686_12_gram860_left_eq box27686_12_gram860_right_eq box27686_12_gram861_checked box27686_12_gram862_checked

def box27686_12_gram858 : Tree 12 := .split 3 0xa341a471a051 3 7 (50268882868830) box27686_12_gram859 box27686_12_gram860
private theorem box27686_12_gram858_checked : box27686_12_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram857_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram858_run box27686_12_gram858_left_eq box27686_12_gram858_right_eq box27686_12_gram859_checked box27686_12_gram860_checked

private def box27686_12_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram857_right.bind (run row27686Orientation.signs 4 0xa34175a1a471a051))).map Grid.toRows)
private def box27686_12_gram863_run0 : Option (Grid 12) := box27686_12_gram863_run0Rows.map Grid.ofRows
private theorem box27686_12_gram863_run0_eq : (box27686_12_gram857_right.bind (run row27686Orientation.signs 4 0xa34175a1a471a051)) = box27686_12_gram863_run0 := by decide +kernel

private theorem box27686_12_gram863_run : box27686_12_gram857_right.bind (run row27686Orientation.signs 4 0xa34175a1a471a051) = box27686_12_gram863_run0 :=
  box27686_12_gram863_run0_eq

private def box27686_12_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram863_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram863_left : Option (Grid 12) := box27686_12_gram863_leftRows.map Grid.ofRows
private theorem box27686_12_gram863_left_eq : splitChild? row27686Orientation.signs box27686_12_gram863_run0 0 0 3 7 (50268882868830) false = box27686_12_gram863_left := by decide +kernel

private def box27686_12_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram863_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram863_right : Option (Grid 12) := box27686_12_gram863_rightRows.map Grid.ofRows
private theorem box27686_12_gram863_right_eq : splitChild? row27686Orientation.signs box27686_12_gram863_run0 0 0 3 7 (50268882868830) true = box27686_12_gram863_right := by decide +kernel

private def box27686_12_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram863_left.bind (run row27686Orientation.signs 17 0x8493a273807332a084a798a387a3a273a341503140313270a940a073537143717031))).map Grid.toRows)
private def box27686_12_gram864_run0 : Option (Grid 12) := box27686_12_gram864_run0Rows.map Grid.ofRows
private theorem box27686_12_gram864_run0_eq : (box27686_12_gram863_left.bind (run row27686Orientation.signs 17 0x8493a273807332a084a798a387a3a273a341503140313270a940a073537143717031)) = box27686_12_gram864_run0 := by decide +kernel

private theorem box27686_12_gram864_run : box27686_12_gram863_left.bind (run row27686Orientation.signs 17 0x8493a273807332a084a798a387a3a273a341503140313270a940a073537143717031) = box27686_12_gram864_run0 :=
  box27686_12_gram864_run0_eq

private def box27686_12_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram864_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram864_left : Option (Grid 12) := box27686_12_gram864_leftRows.map Grid.ofRows
private theorem box27686_12_gram864_left_eq : splitChild? row27686Orientation.signs box27686_12_gram864_run0 0 0 1 10 (148025120143701) false = box27686_12_gram864_left := by decide +kernel

private def box27686_12_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram864_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram864_right : Option (Grid 12) := box27686_12_gram864_rightRows.map Grid.ofRows
private theorem box27686_12_gram864_right_eq : splitChild? row27686Orientation.signs box27686_12_gram864_run0 0 0 1 10 (148025120143701) true = box27686_12_gram864_right := by decide +kernel

private def box27686_12_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram864_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273a34132a0b39843a7b79498a39873a273b792a34192a032a0a490a940974097a387a390a370a3a9839873a273a073a34132a0a9409840974084a787a390a380a38493a983a2739273a07375a1a471a051a34132a09840))).map Grid.toRows)
private def box27686_12_gram865_run0 : Option (Grid 12) := box27686_12_gram865_run0Rows.map Grid.ofRows
private theorem box27686_12_gram865_run0_eq : (box27686_12_gram864_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273a34132a0b39843a7b79498a39873a273b792a34192a032a0a490a940974097a387a390a370a3a9839873a273a073a34132a0a9409840974084a787a390a380a38493a983a2739273a07375a1a471a051a34132a09840)) = box27686_12_gram865_run0 := by decide +kernel

private def box27686_12_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram865_run0.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273a34132a0b39843a7b79498a39873a273b792a34192a0))).map Grid.toRows)
private def box27686_12_gram865_run32 : Option (Grid 12) := box27686_12_gram865_run32Rows.map Grid.ofRows
private theorem box27686_12_gram865_run32_eq : (box27686_12_gram865_run0.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273a34132a0b39843a7b79498a39873a273b792a34192a0)) = box27686_12_gram865_run32 := by decide +kernel

private theorem box27686_12_gram865_run : box27686_12_gram864_left.bind (run row27686Orientation.signs 48 0x52b6b2a3b573a2735273a34132a0b39843a7b79498a39873a273b792a34192a032a0a490a940974097a387a390a370a3a9839873a273a073a34132a0a9409840974084a787a390a380a38493a983a2739273a07375a1a471a051a34132a09840) = box27686_12_gram865_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b6b2a3b573a2735273a34132a0b39843a7b79498a39873a273b792a34192a032a0a490a940974097a387a390a370a3a9839873a273a073a34132a0a9409840974084a787a390a380a38493a983a2739273a07375a1a471a051a34132a09840 box27686_12_gram865_run0_eq (box27686_12_gram865_run32_eq)

def box27686_12_gram865 : Tree 12 := .close 48 0x52b6b2a3b573a2735273a34132a0b39843a7b79498a39873a273b792a34192a032a0a490a940974097a387a390a370a3a9839873a273a073a34132a0a9409840974084a787a390a380a38493a983a2739273a07375a1a471a051a34132a09840
private theorem box27686_12_gram865_checked : box27686_12_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram864_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram865_run (by decide +kernel)

private def box27686_12_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram864_right.bind (run row27686Orientation.signs 32 0xa283a273a382826132a086b996b898b661a596a39873a273827321739671a651a62186217621632132a0a940974091a561a590a38793a2738273217376a2a62132a0a940974061a5a67587a375a390a370a38793a9839573a2732173a3414031a62132a0a940974043a761a5a675a2732173a07363725371a341403132a0984084a743a787a375a370a38493a273a471a051a34132a09840))).map Grid.toRows)
private def box27686_12_gram866_run0 : Option (Grid 12) := box27686_12_gram866_run0Rows.map Grid.ofRows
private theorem box27686_12_gram866_run0_eq : (box27686_12_gram864_right.bind (run row27686Orientation.signs 32 0xa283a273a382826132a086b996b898b661a596a39873a273827321739671a651a62186217621632132a0a940974091a561a590a38793a2738273217376a2a62132a0a940974061a5a67587a375a390a370a38793a9839573a2732173a3414031a62132a0a940974043a761a5a675a2732173a07363725371a341403132a0984084a743a787a375a370a38493a273a471a051a34132a09840)) = box27686_12_gram866_run0 := by decide +kernel

private def box27686_12_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram866_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826132a086b996b898b661a596a39873a273827321739671a651a62186217621632132a0a940974091a561a590a38793a2738273217376a2a62132a0a940974061a5a67587a375a390a370a38793a9839573))).map Grid.toRows)
private def box27686_12_gram866_run32 : Option (Grid 12) := box27686_12_gram866_run32Rows.map Grid.ofRows
private theorem box27686_12_gram866_run32_eq : (box27686_12_gram866_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826132a086b996b898b661a596a39873a273827321739671a651a62186217621632132a0a940974091a561a590a38793a2738273217376a2a62132a0a940974061a5a67587a375a390a370a38793a9839573)) = box27686_12_gram866_run32 := by decide +kernel

private def box27686_12_gram866_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram866_run32.bind (run row27686Orientation.signs 12 0xa283a273a382826132a086b996b898b661a596a39873a273))).map Grid.toRows)
private def box27686_12_gram866_run64 : Option (Grid 12) := box27686_12_gram866_run64Rows.map Grid.ofRows
private theorem box27686_12_gram866_run64_eq : (box27686_12_gram866_run32.bind (run row27686Orientation.signs 12 0xa283a273a382826132a086b996b898b661a596a39873a273)) = box27686_12_gram866_run64 := by decide +kernel

private theorem box27686_12_gram866_run : box27686_12_gram864_right.bind (run row27686Orientation.signs 76 0xa283a273a382826132a086b996b898b661a596a39873a273827321739671a651a62186217621632132a0a940974091a561a590a38793a2738273217376a2a62132a0a940974061a5a67587a375a390a370a38793a9839573a2732173a3414031a62132a0a940974043a761a5a675a2732173a07363725371a341403132a0984084a743a787a375a370a38493a273a471a051a34132a09840) = box27686_12_gram866_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xa283a273a382826132a086b996b898b661a596a39873a273827321739671a651a62186217621632132a0a940974091a561a590a38793a2738273217376a2a62132a0a940974061a5a67587a375a390a370a38793a9839573a2732173a3414031a62132a0a940974043a761a5a675a2732173a07363725371a341403132a0984084a743a787a375a370a38493a273a471a051a34132a09840 box27686_12_gram866_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xa283a273a382826132a086b996b898b661a596a39873a273827321739671a651a62186217621632132a0a940974091a561a590a38793a2738273217376a2a62132a0a940974061a5a67587a375a390a370a38793a9839573 box27686_12_gram866_run32_eq (box27686_12_gram866_run64_eq))

def box27686_12_gram866 : Tree 12 := .close 76 0xa283a273a382826132a086b996b898b661a596a39873a273827321739671a651a62186217621632132a0a940974091a561a590a38793a2738273217376a2a62132a0a940974061a5a67587a375a390a370a38793a9839573a2732173a3414031a62132a0a940974043a761a5a675a2732173a07363725371a341403132a0984084a743a787a375a370a38493a273a471a051a34132a09840
private theorem box27686_12_gram866_checked : box27686_12_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram864_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram866_run (by decide +kernel)

def box27686_12_gram864 : Tree 12 := .split 17 0x8493a273807332a084a798a387a3a273a341503140313270a940a073537143717031 1 10 (148025120143701) box27686_12_gram865 box27686_12_gram866
private theorem box27686_12_gram864_checked : box27686_12_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram863_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram864_run box27686_12_gram864_left_eq box27686_12_gram864_right_eq box27686_12_gram865_checked box27686_12_gram866_checked

private def box27686_12_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram863_right.bind (run row27686Orientation.signs 23 0x8493a27332a098408493a27332a0a27332a0a27380735431403132a084a787a3a273a07353714371327175317031))).map Grid.toRows)
private def box27686_12_gram867_run0 : Option (Grid 12) := box27686_12_gram867_run0Rows.map Grid.ofRows
private theorem box27686_12_gram867_run0_eq : (box27686_12_gram863_right.bind (run row27686Orientation.signs 23 0x8493a27332a098408493a27332a0a27332a0a27380735431403132a084a787a3a273a07353714371327175317031)) = box27686_12_gram867_run0 := by decide +kernel

private theorem box27686_12_gram867_run : box27686_12_gram863_right.bind (run row27686Orientation.signs 23 0x8493a27332a098408493a27332a0a27332a0a27380735431403132a084a787a3a273a07353714371327175317031) = box27686_12_gram867_run0 :=
  box27686_12_gram867_run0_eq

private def box27686_12_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram867_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram867_left : Option (Grid 12) := box27686_12_gram867_leftRows.map Grid.ofRows
private theorem box27686_12_gram867_left_eq : splitChild? row27686Orientation.signs box27686_12_gram867_run0 0 0 1 10 (148025120143701) false = box27686_12_gram867_left := by decide +kernel

private def box27686_12_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram867_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram867_right : Option (Grid 12) := box27686_12_gram867_rightRows.map Grid.ofRows
private theorem box27686_12_gram867_right_eq : splitChild? row27686Orientation.signs box27686_12_gram867_run0 0 0 1 10 (148025120143701) true = box27686_12_gram867_right := by decide +kernel

private def box27686_12_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram867_left.bind (run row27686Orientation.signs 29 0xa09490a3a983a471a34143a771a4a490a94090a3a983a341403198a0a490a94090a3a983a0734351a341a940984084a787a354a1a471a051a341))).map Grid.toRows)
private def box27686_12_gram868_run0 : Option (Grid 12) := box27686_12_gram868_run0Rows.map Grid.ofRows
private theorem box27686_12_gram868_run0_eq : (box27686_12_gram867_left.bind (run row27686Orientation.signs 29 0xa09490a3a983a471a34143a771a4a490a94090a3a983a341403198a0a490a94090a3a983a0734351a341a940984084a787a354a1a471a051a341)) = box27686_12_gram868_run0 := by decide +kernel

private theorem box27686_12_gram868_run : box27686_12_gram867_left.bind (run row27686Orientation.signs 29 0xa09490a3a983a471a34143a771a4a490a94090a3a983a341403198a0a490a94090a3a983a0734351a341a940984084a787a354a1a471a051a341) = box27686_12_gram868_run0 :=
  box27686_12_gram868_run0_eq

def box27686_12_gram868 : Tree 12 := .close 29 0xa09490a3a983a471a34143a771a4a490a94090a3a983a341403198a0a490a94090a3a983a0734351a341a940984084a787a354a1a471a051a341
private theorem box27686_12_gram868_checked : box27686_12_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram867_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram868_run (by decide +kernel)

private def box27686_12_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram867_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967386217621632132a0974086b982a796a561a598739573a27382732173967276a14031a62132a0a9409740954043a761a5a67587a375a392a390a370a38793a983a27392732173a07363725371a341543150314031a62132a0a940974043a761a5a67575a370a3a2732173a07353714351a341403132a0984084a743a7437587a38493a27375a154a1a471a051a34132a09840))).map Grid.toRows)
private def box27686_12_gram869_run0 : Option (Grid 12) := box27686_12_gram869_run0Rows.map Grid.ofRows
private theorem box27686_12_gram869_run0_eq : (box27686_12_gram867_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967386217621632132a0974086b982a796a561a598739573a27382732173967276a14031a62132a0a9409740954043a761a5a67587a375a392a390a370a38793a983a27392732173a07363725371a341543150314031a62132a0a940974043a761a5a67575a370a3a2732173a07353714351a341403132a0984084a743a7437587a38493a27375a154a1a471a051a34132a09840)) = box27686_12_gram869_run0 := by decide +kernel

private def box27686_12_gram869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram869_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967386217621632132a0974086b982a796a561a598739573a27382732173967276a14031a62132a0a9409740954043a761a5a67587a375a392a390a370a38793a983a27392732173a07363725371a34154315031))).map Grid.toRows)
private def box27686_12_gram869_run32 : Option (Grid 12) := box27686_12_gram869_run32Rows.map Grid.ofRows
private theorem box27686_12_gram869_run32_eq : (box27686_12_gram869_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967386217621632132a0974086b982a796a561a598739573a27382732173967276a14031a62132a0a9409740954043a761a5a67587a375a392a390a370a38793a983a27392732173a07363725371a34154315031)) = box27686_12_gram869_run32 := by decide +kernel

private def box27686_12_gram869_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram869_run32.bind (run row27686Orientation.signs 14 0x63b8b39898b69873967386217621632132a0974086b982a796a561a5))).map Grid.toRows)
private def box27686_12_gram869_run64 : Option (Grid 12) := box27686_12_gram869_run64Rows.map Grid.ofRows
private theorem box27686_12_gram869_run64_eq : (box27686_12_gram869_run32.bind (run row27686Orientation.signs 14 0x63b8b39898b69873967386217621632132a0974086b982a796a561a5)) = box27686_12_gram869_run64 := by decide +kernel

private theorem box27686_12_gram869_run : box27686_12_gram867_right.bind (run row27686Orientation.signs 78 0x63b8b39898b69873967386217621632132a0974086b982a796a561a598739573a27382732173967276a14031a62132a0a9409740954043a761a5a67587a375a392a390a370a38793a983a27392732173a07363725371a341543150314031a62132a0a940974043a761a5a67575a370a3a2732173a07353714351a341403132a0984084a743a7437587a38493a27375a154a1a471a051a34132a09840) = box27686_12_gram869_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x63b8b39898b69873967386217621632132a0974086b982a796a561a598739573a27382732173967276a14031a62132a0a9409740954043a761a5a67587a375a392a390a370a38793a983a27392732173a07363725371a341543150314031a62132a0a940974043a761a5a67575a370a3a2732173a07353714351a341403132a0984084a743a7437587a38493a27375a154a1a471a051a34132a09840 box27686_12_gram869_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x63b8b39898b69873967386217621632132a0974086b982a796a561a598739573a27382732173967276a14031a62132a0a9409740954043a761a5a67587a375a392a390a370a38793a983a27392732173a07363725371a34154315031 box27686_12_gram869_run32_eq (box27686_12_gram869_run64_eq))

def box27686_12_gram869 : Tree 12 := .close 78 0x63b8b39898b69873967386217621632132a0974086b982a796a561a598739573a27382732173967276a14031a62132a0a9409740954043a761a5a67587a375a392a390a370a38793a983a27392732173a07363725371a341543150314031a62132a0a940974043a761a5a67575a370a3a2732173a07353714351a341403132a0984084a743a7437587a38493a27375a154a1a471a051a34132a09840
private theorem box27686_12_gram869_checked : box27686_12_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram867_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram869_run (by decide +kernel)

def box27686_12_gram867 : Tree 12 := .split 23 0x8493a27332a098408493a27332a0a27332a0a27380735431403132a084a787a3a273a07353714371327175317031 1 10 (148025120143701) box27686_12_gram868 box27686_12_gram869
private theorem box27686_12_gram867_checked : box27686_12_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram863_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram867_run box27686_12_gram867_left_eq box27686_12_gram867_right_eq box27686_12_gram868_checked box27686_12_gram869_checked

def box27686_12_gram863 : Tree 12 := .split 4 0xa34175a1a471a051 3 7 (50268882868830) box27686_12_gram864 box27686_12_gram867
private theorem box27686_12_gram863_checked : box27686_12_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram857_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram863_run box27686_12_gram863_left_eq box27686_12_gram863_right_eq box27686_12_gram864_checked box27686_12_gram867_checked

def box27686_12_gram857 : Tree 12 := .split 11 0x5041403143714351a941974195419173a47154716371 1 10 (136392300865726) box27686_12_gram858 box27686_12_gram863
theorem box27686_12_gram857_checked : box27686_12_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram856_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram857_run box27686_12_gram857_left_eq box27686_12_gram857_right_eq box27686_12_gram858_checked box27686_12_gram863_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
