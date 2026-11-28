module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram856_left.bind (run row27686Orientation.signs 4 0x9541547175a17031))).map Grid.toRows)
private def box27686_5_gram857_run0 : Option (Grid 12) := box27686_5_gram857_run0Rows.map Grid.ofRows
private theorem box27686_5_gram857_run0_eq : (box27686_5_gram856_left.bind (run row27686Orientation.signs 4 0x9541547175a17031)) = box27686_5_gram857_run0 := by decide +kernel

private theorem box27686_5_gram857_run : box27686_5_gram856_left.bind (run row27686Orientation.signs 4 0x9541547175a17031) = box27686_5_gram857_run0 :=
  box27686_5_gram857_run0_eq

private def box27686_5_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram857_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram857_left : Option (Grid 12) := box27686_5_gram857_leftRows.map Grid.ofRows
private theorem box27686_5_gram857_left_eq : splitChild? row27686Orientation.signs box27686_5_gram857_run0 0 0 1 10 (134169114948800) false = box27686_5_gram857_left := by decide +kernel

private def box27686_5_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram857_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram857_right : Option (Grid 12) := box27686_5_gram857_rightRows.map Grid.ofRows
private theorem box27686_5_gram857_right_eq : splitChild? row27686Orientation.signs box27686_5_gram857_run0 0 0 1 10 (134169114948800) true = box27686_5_gram857_right := by decide +kernel

private def box27686_5_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram857_left.bind (run row27686Orientation.signs 6 0xa05143a7507375a1a471a371))).map Grid.toRows)
private def box27686_5_gram858_run0 : Option (Grid 12) := box27686_5_gram858_run0Rows.map Grid.ofRows
private theorem box27686_5_gram858_run0_eq : (box27686_5_gram857_left.bind (run row27686Orientation.signs 6 0xa05143a7507375a1a471a371)) = box27686_5_gram858_run0 := by decide +kernel

private theorem box27686_5_gram858_run : box27686_5_gram857_left.bind (run row27686Orientation.signs 6 0xa05143a7507375a1a471a371) = box27686_5_gram858_run0 :=
  box27686_5_gram858_run0_eq

private def box27686_5_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram858_run0 0 0 3 7 (96085928685271) false).map Grid.toRows)
private def box27686_5_gram858_left : Option (Grid 12) := box27686_5_gram858_leftRows.map Grid.ofRows
private theorem box27686_5_gram858_left_eq : splitChild? row27686Orientation.signs box27686_5_gram858_run0 0 0 3 7 (96085928685271) false = box27686_5_gram858_left := by decide +kernel

private def box27686_5_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram858_run0 0 0 3 7 (96085928685271) true).map Grid.toRows)
private def box27686_5_gram858_right : Option (Grid 12) := box27686_5_gram858_rightRows.map Grid.ofRows
private theorem box27686_5_gram858_right_eq : splitChild? row27686Orientation.signs box27686_5_gram858_run0 0 0 3 7 (96085928685271) true = box27686_5_gram858_right := by decide +kernel

private def box27686_5_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram858_left.bind (run row27686Orientation.signs 5 0x4031923043a7a3714371))).map Grid.toRows)
private def box27686_5_gram859_run0 : Option (Grid 12) := box27686_5_gram859_run0Rows.map Grid.ofRows
private theorem box27686_5_gram859_run0_eq : (box27686_5_gram858_left.bind (run row27686Orientation.signs 5 0x4031923043a7a3714371)) = box27686_5_gram859_run0 := by decide +kernel

private theorem box27686_5_gram859_run : box27686_5_gram858_left.bind (run row27686Orientation.signs 5 0x4031923043a7a3714371) = box27686_5_gram859_run0 :=
  box27686_5_gram859_run0_eq

private def box27686_5_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram859_run0 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram859_left : Option (Grid 12) := box27686_5_gram859_leftRows.map Grid.ofRows
private theorem box27686_5_gram859_left_eq : splitChild? row27686Orientation.signs box27686_5_gram859_run0 0 0 1 7 (-51654193053204) false = box27686_5_gram859_left := by decide +kernel

private def box27686_5_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram859_run0 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram859_right : Option (Grid 12) := box27686_5_gram859_rightRows.map Grid.ofRows
private theorem box27686_5_gram859_right_eq : splitChild? row27686Orientation.signs box27686_5_gram859_run0 0 0 1 7 (-51654193053204) true = box27686_5_gram859_right := by decide +kernel

private def box27686_5_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram859_left.bind (run row27686Orientation.signs 32 0x409884a7a487807387a140818741903180318490984084a7a4879174819397839173807387a18741903184a08490984084a79174819397839173807387a1874191748193978387a198a0849381938073403198a084a0a940983084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_5_gram860_run0 : Option (Grid 12) := box27686_5_gram860_run0Rows.map Grid.ofRows
private theorem box27686_5_gram860_run0_eq : (box27686_5_gram859_left.bind (run row27686Orientation.signs 32 0x409884a7a487807387a140818741903180318490984084a7a4879174819397839173807387a18741903184a08490984084a79174819397839173807387a1874191748193978387a198a0849381938073403198a084a0a940983084a787a380a3a0739143a471a37143717031)) = box27686_5_gram860_run0 := by decide +kernel

private def box27686_5_gram860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram860_run0.bind (run row27686Orientation.signs 22 0x409884a7a487807387a140818741903180318490984084a7a4879174819397839173807387a18741903184a0))).map Grid.toRows)
private def box27686_5_gram860_run32 : Option (Grid 12) := box27686_5_gram860_run32Rows.map Grid.ofRows
private theorem box27686_5_gram860_run32_eq : (box27686_5_gram860_run0.bind (run row27686Orientation.signs 22 0x409884a7a487807387a140818741903180318490984084a7a4879174819397839173807387a18741903184a0)) = box27686_5_gram860_run32 := by decide +kernel

private theorem box27686_5_gram860_run : box27686_5_gram859_left.bind (run row27686Orientation.signs 54 0x409884a7a487807387a140818741903180318490984084a7a4879174819397839173807387a18741903184a08490984084a79174819397839173807387a1874191748193978387a198a0849381938073403198a084a0a940983084a787a380a3a0739143a471a37143717031) = box27686_5_gram860_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409884a7a487807387a140818741903180318490984084a7a4879174819397839173807387a18741903184a08490984084a79174819397839173807387a1874191748193978387a198a0849381938073403198a084a0a940983084a787a380a3a0739143a471a37143717031 box27686_5_gram860_run0_eq (box27686_5_gram860_run32_eq)

def box27686_5_gram860 : Tree 12 := .close 54 0x409884a7a487807387a140818741903180318490984084a7a4879174819397839173807387a18741903184a08490984084a79174819397839173807387a1874191748193978387a198a0849381938073403198a084a0a940983084a787a380a3a0739143a471a37143717031
private theorem box27686_5_gram860_checked : box27686_5_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram859_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram860_run (by decide +kernel)

private def box27686_5_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram859_right.bind (run row27686Orientation.signs 26 0xb183b398984084a0807387a184938193984084939143403184a03270984084a743a787a380a3a073a0726072a471a37143717031))).map Grid.toRows)
private def box27686_5_gram861_run0 : Option (Grid 12) := box27686_5_gram861_run0Rows.map Grid.ofRows
private theorem box27686_5_gram861_run0_eq : (box27686_5_gram859_right.bind (run row27686Orientation.signs 26 0xb183b398984084a0807387a184938193984084939143403184a03270984084a743a787a380a3a073a0726072a471a37143717031)) = box27686_5_gram861_run0 := by decide +kernel

private theorem box27686_5_gram861_run : box27686_5_gram859_right.bind (run row27686Orientation.signs 26 0xb183b398984084a0807387a184938193984084939143403184a03270984084a743a787a380a3a073a0726072a471a37143717031) = box27686_5_gram861_run0 :=
  box27686_5_gram861_run0_eq

private def box27686_5_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram861_run0 0 0 1 10 (122381268963715) false).map Grid.toRows)
private def box27686_5_gram861_left : Option (Grid 12) := box27686_5_gram861_leftRows.map Grid.ofRows
private theorem box27686_5_gram861_left_eq : splitChild? row27686Orientation.signs box27686_5_gram861_run0 0 0 1 10 (122381268963715) false = box27686_5_gram861_left := by decide +kernel

private def box27686_5_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram861_run0 0 0 1 10 (122381268963715) true).map Grid.toRows)
private def box27686_5_gram861_right : Option (Grid 12) := box27686_5_gram861_rightRows.map Grid.ofRows
private theorem box27686_5_gram861_right_eq : splitChild? row27686Orientation.signs box27686_5_gram861_run0 0 0 1 10 (122381268963715) true = box27686_5_gram861_right := by decide +kernel

private def box27686_5_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram861_left.bind (run row27686Orientation.signs 32 0x52b6b273b792b78192a0a980b398b597b29781935273b792b781957187419731903192a0a9409840b1849174b793a9839783a273a073807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_5_gram862_run0 : Option (Grid 12) := box27686_5_gram862_run0Rows.map Grid.ofRows
private theorem box27686_5_gram862_run0_eq : (box27686_5_gram861_left.bind (run row27686Orientation.signs 32 0x52b6b273b792b78192a0a980b398b597b29781935273b792b781957187419731903192a0a9409840b1849174b793a9839783a273a073807387a175a184a1a471a371)) = box27686_5_gram862_run0 := by decide +kernel

private def box27686_5_gram862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram862_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_5_gram862_run32 : Option (Grid 12) := box27686_5_gram862_run32Rows.map Grid.ofRows
private theorem box27686_5_gram862_run32_eq : (box27686_5_gram862_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_5_gram862_run32 := by decide +kernel

private theorem box27686_5_gram862_run : box27686_5_gram861_left.bind (run row27686Orientation.signs 33 0x52b6b273b792b78192a0a980b398b597b29781935273b792b781957187419731903192a0a9409840b1849174b793a9839783a273a073807387a175a184a1a471a371) = box27686_5_gram862_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b273b792b78192a0a980b398b597b29781935273b792b781957187419731903192a0a9409840b1849174b793a9839783a273a073807387a175a184a1a471a371 box27686_5_gram862_run0_eq (box27686_5_gram862_run32_eq)

def box27686_5_gram862 : Tree 12 := .close 33 0x52b6b273b792b78192a0a980b398b597b29781935273b792b781957187419731903192a0a9409840b1849174b793a9839783a273a073807387a175a184a1a471a371
private theorem box27686_5_gram862_checked : box27686_5_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram861_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram862_run (by decide +kernel)

private def box27686_5_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram861_right.bind (run row27686Orientation.signs 32 0x216561828261862186b996b861a58273a653635287a186219840864021a763758193a273827352737692649296726472973184a092a042a032a0a980a94082a7917497838073637287a1a0518741503184938193a273914390435371403184a0213043a742a732a761a5a273a07375a1a471a371))).map Grid.toRows)
private def box27686_5_gram863_run0 : Option (Grid 12) := box27686_5_gram863_run0Rows.map Grid.ofRows
private theorem box27686_5_gram863_run0_eq : (box27686_5_gram861_right.bind (run row27686Orientation.signs 32 0x216561828261862186b996b861a58273a653635287a186219840864021a763758193a273827352737692649296726472973184a092a042a032a0a980a94082a7917497838073637287a1a0518741503184938193a273914390435371403184a0213043a742a732a761a5a273a07375a1a471a371)) = box27686_5_gram863_run0 := by decide +kernel

private def box27686_5_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram863_run0.bind (run row27686Orientation.signs 26 0x216561828261862186b996b861a58273a653635287a186219840864021a763758193a273827352737692649296726472973184a0))).map Grid.toRows)
private def box27686_5_gram863_run32 : Option (Grid 12) := box27686_5_gram863_run32Rows.map Grid.ofRows
private theorem box27686_5_gram863_run32_eq : (box27686_5_gram863_run0.bind (run row27686Orientation.signs 26 0x216561828261862186b996b861a58273a653635287a186219840864021a763758193a273827352737692649296726472973184a0)) = box27686_5_gram863_run32 := by decide +kernel

private theorem box27686_5_gram863_run : box27686_5_gram861_right.bind (run row27686Orientation.signs 58 0x216561828261862186b996b861a58273a653635287a186219840864021a763758193a273827352737692649296726472973184a092a042a032a0a980a94082a7917497838073637287a1a0518741503184938193a273914390435371403184a0213043a742a732a761a5a273a07375a1a471a371) = box27686_5_gram863_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x216561828261862186b996b861a58273a653635287a186219840864021a763758193a273827352737692649296726472973184a092a042a032a0a980a94082a7917497838073637287a1a0518741503184938193a273914390435371403184a0213043a742a732a761a5a273a07375a1a471a371 box27686_5_gram863_run0_eq (box27686_5_gram863_run32_eq)

def box27686_5_gram863 : Tree 12 := .close 58 0x216561828261862186b996b861a58273a653635287a186219840864021a763758193a273827352737692649296726472973184a092a042a032a0a980a94082a7917497838073637287a1a0518741503184938193a273914390435371403184a0213043a742a732a761a5a273a07375a1a471a371
private theorem box27686_5_gram863_checked : box27686_5_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram861_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram863_run (by decide +kernel)

def box27686_5_gram861 : Tree 12 := .split 26 0xb183b398984084a0807387a184938193984084939143403184a03270984084a743a787a380a3a073a0726072a471a37143717031 1 10 (122381268963715) box27686_5_gram862 box27686_5_gram863
private theorem box27686_5_gram861_checked : box27686_5_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram859_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram861_run box27686_5_gram861_left_eq box27686_5_gram861_right_eq box27686_5_gram862_checked box27686_5_gram863_checked

def box27686_5_gram859 : Tree 12 := .split 5 0x4031923043a7a3714371 1 7 (-51654193053204) box27686_5_gram860 box27686_5_gram861
private theorem box27686_5_gram859_checked : box27686_5_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram858_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram859_run box27686_5_gram859_left_eq box27686_5_gram859_right_eq box27686_5_gram860_checked box27686_5_gram861_checked

private def box27686_5_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram858_right.bind (run row27686Orientation.signs 3 0x923040314371))).map Grid.toRows)
private def box27686_5_gram864_run0 : Option (Grid 12) := box27686_5_gram864_run0Rows.map Grid.ofRows
private theorem box27686_5_gram864_run0_eq : (box27686_5_gram858_right.bind (run row27686Orientation.signs 3 0x923040314371)) = box27686_5_gram864_run0 := by decide +kernel

private theorem box27686_5_gram864_run : box27686_5_gram858_right.bind (run row27686Orientation.signs 3 0x923040314371) = box27686_5_gram864_run0 :=
  box27686_5_gram864_run0_eq

private def box27686_5_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram864_run0 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram864_left : Option (Grid 12) := box27686_5_gram864_leftRows.map Grid.ofRows
private theorem box27686_5_gram864_left_eq : splitChild? row27686Orientation.signs box27686_5_gram864_run0 0 0 1 7 (-51654193053204) false = box27686_5_gram864_left := by decide +kernel

private def box27686_5_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram864_run0 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram864_right : Option (Grid 12) := box27686_5_gram864_rightRows.map Grid.ofRows
private theorem box27686_5_gram864_right_eq : splitChild? row27686Orientation.signs box27686_5_gram864_run0 0 0 1 7 (-51654193053204) true = box27686_5_gram864_right := by decide +kernel

private def box27686_5_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram864_left.bind (run row27686Orientation.signs 32 0x52b6b573b781b28182715271874184902180b19882a7b1849174b2a3b7939783b1838173807387a187418490b3988193984091749783807387a1a27184a084908193a2732173807387a1403198a084a03270a94087a3a0738073914375a1a471a3714371327170517031))).map Grid.toRows)
private def box27686_5_gram865_run0 : Option (Grid 12) := box27686_5_gram865_run0Rows.map Grid.ofRows
private theorem box27686_5_gram865_run0_eq : (box27686_5_gram864_left.bind (run row27686Orientation.signs 32 0x52b6b573b781b28182715271874184902180b19882a7b1849174b2a3b7939783b1838173807387a187418490b3988193984091749783807387a1a27184a084908193a2732173807387a1403198a084a03270a94087a3a0738073914375a1a471a3714371327170517031)) = box27686_5_gram865_run0 := by decide +kernel

private def box27686_5_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram865_run0.bind (run row27686Orientation.signs 21 0x52b6b573b781b28182715271874184902180b19882a7b1849174b2a3b7939783b1838173807387a18741))).map Grid.toRows)
private def box27686_5_gram865_run32 : Option (Grid 12) := box27686_5_gram865_run32Rows.map Grid.ofRows
private theorem box27686_5_gram865_run32_eq : (box27686_5_gram865_run0.bind (run row27686Orientation.signs 21 0x52b6b573b781b28182715271874184902180b19882a7b1849174b2a3b7939783b1838173807387a18741)) = box27686_5_gram865_run32 := by decide +kernel

private theorem box27686_5_gram865_run : box27686_5_gram864_left.bind (run row27686Orientation.signs 53 0x52b6b573b781b28182715271874184902180b19882a7b1849174b2a3b7939783b1838173807387a187418490b3988193984091749783807387a1a27184a084908193a2732173807387a1403198a084a03270a94087a3a0738073914375a1a471a3714371327170517031) = box27686_5_gram865_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b573b781b28182715271874184902180b19882a7b1849174b2a3b7939783b1838173807387a187418490b3988193984091749783807387a1a27184a084908193a2732173807387a1403198a084a03270a94087a3a0738073914375a1a471a3714371327170517031 box27686_5_gram865_run0_eq (box27686_5_gram865_run32_eq)

def box27686_5_gram865 : Tree 12 := .close 53 0x52b6b573b781b28182715271874184902180b19882a7b1849174b2a3b7939783b1838173807387a187418490b3988193984091749783807387a1a27184a084908193a2732173807387a1403198a084a03270a94087a3a0738073914375a1a471a3714371327170517031
private theorem box27686_5_gram865_checked : box27686_5_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram864_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram865_run (by decide +kernel)

private def box27686_5_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram864_right.bind (run row27686Orientation.signs 20 0x84a0213084938193a2739143403198a03270a94043a732a780a3a073a0726072a471a37143717031))).map Grid.toRows)
private def box27686_5_gram866_run0 : Option (Grid 12) := box27686_5_gram866_run0Rows.map Grid.ofRows
private theorem box27686_5_gram866_run0_eq : (box27686_5_gram864_right.bind (run row27686Orientation.signs 20 0x84a0213084938193a2739143403198a03270a94043a732a780a3a073a0726072a471a37143717031)) = box27686_5_gram866_run0 := by decide +kernel

private theorem box27686_5_gram866_run : box27686_5_gram864_right.bind (run row27686Orientation.signs 20 0x84a0213084938193a2739143403198a03270a94043a732a780a3a073a0726072a471a37143717031) = box27686_5_gram866_run0 :=
  box27686_5_gram866_run0_eq

private def box27686_5_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram866_run0 0 0 1 10 (122381268963715) false).map Grid.toRows)
private def box27686_5_gram866_left : Option (Grid 12) := box27686_5_gram866_leftRows.map Grid.ofRows
private theorem box27686_5_gram866_left_eq : splitChild? row27686Orientation.signs box27686_5_gram866_run0 0 0 1 10 (122381268963715) false = box27686_5_gram866_left := by decide +kernel

private def box27686_5_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram866_run0 0 0 1 10 (122381268963715) true).map Grid.toRows)
private def box27686_5_gram866_right : Option (Grid 12) := box27686_5_gram866_rightRows.map Grid.ofRows
private theorem box27686_5_gram866_right_eq : splitChild? row27686Orientation.signs box27686_5_gram866_run0 0 0 1 10 (122381268963715) true = box27686_5_gram866_right := by decide +kernel

private def box27686_5_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram866_left.bind (run row27686Orientation.signs 32 0x8642847182714271643164802180637086b960a943a782a742a7a48761a5a6857184708485738173807376929672637287a185a1a05187319031503192a08490a980984086b981938573917376929672647253719731903184a092a042a08490a980a940984091749783a073807387a175a184a1a471a371a271))).map Grid.toRows)
private def box27686_5_gram867_run0 : Option (Grid 12) := box27686_5_gram867_run0Rows.map Grid.ofRows
private theorem box27686_5_gram867_run0_eq : (box27686_5_gram866_left.bind (run row27686Orientation.signs 32 0x8642847182714271643164802180637086b960a943a782a742a7a48761a5a6857184708485738173807376929672637287a185a1a05187319031503192a08490a980984086b981938573917376929672647253719731903184a092a042a08490a980a940984091749783a073807387a175a184a1a471a371a271)) = box27686_5_gram867_run0 := by decide +kernel

private def box27686_5_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram867_run0.bind (run row27686Orientation.signs 29 0x8642847182714271643164802180637086b960a943a782a742a7a48761a5a6857184708485738173807376929672637287a185a1a05187319031))).map Grid.toRows)
private def box27686_5_gram867_run32 : Option (Grid 12) := box27686_5_gram867_run32Rows.map Grid.ofRows
private theorem box27686_5_gram867_run32_eq : (box27686_5_gram867_run0.bind (run row27686Orientation.signs 29 0x8642847182714271643164802180637086b960a943a782a742a7a48761a5a6857184708485738173807376929672637287a185a1a05187319031)) = box27686_5_gram867_run32 := by decide +kernel

private theorem box27686_5_gram867_run : box27686_5_gram866_left.bind (run row27686Orientation.signs 61 0x8642847182714271643164802180637086b960a943a782a742a7a48761a5a6857184708485738173807376929672637287a185a1a05187319031503192a08490a980984086b981938573917376929672647253719731903184a092a042a08490a980a940984091749783a073807387a175a184a1a471a371a271) = box27686_5_gram867_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x8642847182714271643164802180637086b960a943a782a742a7a48761a5a6857184708485738173807376929672637287a185a1a05187319031503192a08490a980984086b981938573917376929672647253719731903184a092a042a08490a980a940984091749783a073807387a175a184a1a471a371a271 box27686_5_gram867_run0_eq (box27686_5_gram867_run32_eq)

def box27686_5_gram867 : Tree 12 := .close 61 0x8642847182714271643164802180637086b960a943a782a742a7a48761a5a6857184708485738173807376929672637287a185a1a05187319031503192a08490a980984086b981938573917376929672647253719731903184a092a042a08490a980a940984091749783a073807387a175a184a1a471a371a271
private theorem box27686_5_gram867_checked : box27686_5_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram866_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram867_run (by decide +kernel)

private def box27686_5_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram866_right.bind (run row27686Orientation.signs 32 0x21868675617587a382a386738273a3728571a2717621a321632121306310321021a761a57692a271a62192a0a980213032a721a761a59783a073807387a175a1a371a271))).map Grid.toRows)
private def box27686_5_gram868_run0 : Option (Grid 12) := box27686_5_gram868_run0Rows.map Grid.ofRows
private theorem box27686_5_gram868_run0_eq : (box27686_5_gram866_right.bind (run row27686Orientation.signs 32 0x21868675617587a382a386738273a3728571a2717621a321632121306310321021a761a57692a271a62192a0a980213032a721a761a59783a073807387a175a1a371a271)) = box27686_5_gram868_run0 := by decide +kernel

private def box27686_5_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram868_run0.bind (run row27686Orientation.signs 2 0x21868675))).map Grid.toRows)
private def box27686_5_gram868_run32 : Option (Grid 12) := box27686_5_gram868_run32Rows.map Grid.ofRows
private theorem box27686_5_gram868_run32_eq : (box27686_5_gram868_run0.bind (run row27686Orientation.signs 2 0x21868675)) = box27686_5_gram868_run32 := by decide +kernel

private theorem box27686_5_gram868_run : box27686_5_gram866_right.bind (run row27686Orientation.signs 34 0x21868675617587a382a386738273a3728571a2717621a321632121306310321021a761a57692a271a62192a0a980213032a721a761a59783a073807387a175a1a371a271) = box27686_5_gram868_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x21868675617587a382a386738273a3728571a2717621a321632121306310321021a761a57692a271a62192a0a980213032a721a761a59783a073807387a175a1a371a271 box27686_5_gram868_run0_eq (box27686_5_gram868_run32_eq)

def box27686_5_gram868 : Tree 12 := .close 34 0x21868675617587a382a386738273a3728571a2717621a321632121306310321021a761a57692a271a62192a0a980213032a721a761a59783a073807387a175a1a371a271
private theorem box27686_5_gram868_checked : box27686_5_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram866_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram868_run (by decide +kernel)

def box27686_5_gram866 : Tree 12 := .split 20 0x84a0213084938193a2739143403198a03270a94043a732a780a3a073a0726072a471a37143717031 1 10 (122381268963715) box27686_5_gram867 box27686_5_gram868
private theorem box27686_5_gram866_checked : box27686_5_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram864_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram866_run box27686_5_gram866_left_eq box27686_5_gram866_right_eq box27686_5_gram867_checked box27686_5_gram868_checked

def box27686_5_gram864 : Tree 12 := .split 3 0x923040314371 1 7 (-51654193053204) box27686_5_gram865 box27686_5_gram866
private theorem box27686_5_gram864_checked : box27686_5_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram858_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram864_run box27686_5_gram864_left_eq box27686_5_gram864_right_eq box27686_5_gram865_checked box27686_5_gram866_checked

def box27686_5_gram858 : Tree 12 := .split 6 0xa05143a7507375a1a471a371 3 7 (96085928685271) box27686_5_gram859 box27686_5_gram864
private theorem box27686_5_gram858_checked : box27686_5_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram857_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram858_run box27686_5_gram858_left_eq box27686_5_gram858_right_eq box27686_5_gram859_checked box27686_5_gram864_checked

private def box27686_5_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram857_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1))).map Grid.toRows)
private def box27686_5_gram869_run0 : Option (Grid 12) := box27686_5_gram869_run0Rows.map Grid.ofRows
private theorem box27686_5_gram869_run0_eq : (box27686_5_gram857_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1)) = box27686_5_gram869_run0 := by decide +kernel

private theorem box27686_5_gram869_run : box27686_5_gram857_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1) = box27686_5_gram869_run0 :=
  box27686_5_gram869_run0_eq

private def box27686_5_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram869_run0 0 0 3 7 (96085928685271) false).map Grid.toRows)
private def box27686_5_gram869_left : Option (Grid 12) := box27686_5_gram869_leftRows.map Grid.ofRows
private theorem box27686_5_gram869_left_eq : splitChild? row27686Orientation.signs box27686_5_gram869_run0 0 0 3 7 (96085928685271) false = box27686_5_gram869_left := by decide +kernel

private def box27686_5_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram869_run0 0 0 3 7 (96085928685271) true).map Grid.toRows)
private def box27686_5_gram869_right : Option (Grid 12) := box27686_5_gram869_rightRows.map Grid.ofRows
private theorem box27686_5_gram869_right_eq : splitChild? row27686Orientation.signs box27686_5_gram869_run0 0 0 3 7 (96085928685271) true = box27686_5_gram869_right := by decide +kernel

private def box27686_5_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram869_left.bind (run row27686Orientation.signs 5 0x3270923032a7a3717031))).map Grid.toRows)
private def box27686_5_gram870_run0 : Option (Grid 12) := box27686_5_gram870_run0Rows.map Grid.ofRows
private theorem box27686_5_gram870_run0_eq : (box27686_5_gram869_left.bind (run row27686Orientation.signs 5 0x3270923032a7a3717031)) = box27686_5_gram870_run0 := by decide +kernel

private theorem box27686_5_gram870_run : box27686_5_gram869_left.bind (run row27686Orientation.signs 5 0x3270923032a7a3717031) = box27686_5_gram870_run0 :=
  box27686_5_gram870_run0_eq

private def box27686_5_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram870_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram870_left : Option (Grid 12) := box27686_5_gram870_leftRows.map Grid.ofRows
private theorem box27686_5_gram870_left_eq : splitChild? row27686Orientation.signs box27686_5_gram870_run0 0 0 1 10 (145956960933885) false = box27686_5_gram870_left := by decide +kernel

private def box27686_5_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram870_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram870_right : Option (Grid 12) := box27686_5_gram870_rightRows.map Grid.ofRows
private theorem box27686_5_gram870_right_eq : splitChild? row27686Orientation.signs box27686_5_gram870_run0 0 0 1 10 (145956960933885) true = box27686_5_gram870_right := by decide +kernel

private def box27686_5_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram870_left.bind (run row27686Orientation.signs 8 0x2130327070a2a05150315371a27375a1))).map Grid.toRows)
private def box27686_5_gram871_run0 : Option (Grid 12) := box27686_5_gram871_run0Rows.map Grid.ofRows
private theorem box27686_5_gram871_run0_eq : (box27686_5_gram870_left.bind (run row27686Orientation.signs 8 0x2130327070a2a05150315371a27375a1)) = box27686_5_gram871_run0 := by decide +kernel

private theorem box27686_5_gram871_run : box27686_5_gram870_left.bind (run row27686Orientation.signs 8 0x2130327070a2a05150315371a27375a1) = box27686_5_gram871_run0 :=
  box27686_5_gram871_run0_eq

private def box27686_5_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram871_run0 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram871_left : Option (Grid 12) := box27686_5_gram871_leftRows.map Grid.ofRows
private theorem box27686_5_gram871_left_eq : splitChild? row27686Orientation.signs box27686_5_gram871_run0 0 0 1 7 (-51654193053204) false = box27686_5_gram871_left := by decide +kernel

private def box27686_5_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram871_run0 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram871_right : Option (Grid 12) := box27686_5_gram871_rightRows.map Grid.ofRows
private theorem box27686_5_gram871_right_eq : splitChild? row27686Orientation.signs box27686_5_gram871_run0 0 0 1 7 (-51654193053204) true = box27686_5_gram871_right := by decide +kernel

private def box27686_5_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram871_left.bind (run row27686Orientation.signs 32 0x862186b996b882a796a586a561a5857382739843967287a184a1957187418541a62184a092a0a9409740213061a5217484938193a983a27380739753984395439143904354714271a051423150314031a62198a084a084903270a9409840213084a743a742a732a787a380a3a273a07375a1a471a37153717031))).map Grid.toRows)
private def box27686_5_gram872_run0 : Option (Grid 12) := box27686_5_gram872_run0Rows.map Grid.ofRows
private theorem box27686_5_gram872_run0_eq : (box27686_5_gram871_left.bind (run row27686Orientation.signs 32 0x862186b996b882a796a586a561a5857382739843967287a184a1957187418541a62184a092a0a9409740213061a5217484938193a983a27380739753984395439143904354714271a051423150314031a62198a084a084903270a9409840213084a743a742a732a787a380a3a273a07375a1a471a37153717031)) = box27686_5_gram872_run0 := by decide +kernel

private def box27686_5_gram872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram872_run0.bind (run row27686Orientation.signs 29 0x862186b996b882a796a586a561a5857382739843967287a184a1957187418541a62184a092a0a9409740213061a5217484938193a983a2738073))).map Grid.toRows)
private def box27686_5_gram872_run32 : Option (Grid 12) := box27686_5_gram872_run32Rows.map Grid.ofRows
private theorem box27686_5_gram872_run32_eq : (box27686_5_gram872_run0.bind (run row27686Orientation.signs 29 0x862186b996b882a796a586a561a5857382739843967287a184a1957187418541a62184a092a0a9409740213061a5217484938193a983a2738073)) = box27686_5_gram872_run32 := by decide +kernel

private theorem box27686_5_gram872_run : box27686_5_gram871_left.bind (run row27686Orientation.signs 61 0x862186b996b882a796a586a561a5857382739843967287a184a1957187418541a62184a092a0a9409740213061a5217484938193a983a27380739753984395439143904354714271a051423150314031a62198a084a084903270a9409840213084a743a742a732a787a380a3a273a07375a1a471a37153717031) = box27686_5_gram872_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x862186b996b882a796a586a561a5857382739843967287a184a1957187418541a62184a092a0a9409740213061a5217484938193a983a27380739753984395439143904354714271a051423150314031a62198a084a084903270a9409840213084a743a742a732a787a380a3a273a07375a1a471a37153717031 box27686_5_gram872_run0_eq (box27686_5_gram872_run32_eq)

def box27686_5_gram872 : Tree 12 := .close 61 0x862186b996b882a796a586a561a5857382739843967287a184a1957187418541a62184a092a0a9409740213061a5217484938193a983a27380739753984395439143904354714271a051423150314031a62198a084a084903270a9409840213084a743a742a732a787a380a3a273a07375a1a471a37153717031
private theorem box27686_5_gram872_checked : box27686_5_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram871_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram872_run (by decide +kernel)

private def box27686_5_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram871_right.bind (run row27686Orientation.signs 17 0x724142312130321043a742a721a7a273a37232712130321032a721a7a273a471a371))).map Grid.toRows)
private def box27686_5_gram873_run0 : Option (Grid 12) := box27686_5_gram873_run0Rows.map Grid.ofRows
private theorem box27686_5_gram873_run0_eq : (box27686_5_gram871_right.bind (run row27686Orientation.signs 17 0x724142312130321043a742a721a7a273a37232712130321032a721a7a273a471a371)) = box27686_5_gram873_run0 := by decide +kernel

private theorem box27686_5_gram873_run : box27686_5_gram871_right.bind (run row27686Orientation.signs 17 0x724142312130321043a742a721a7a273a37232712130321032a721a7a273a471a371) = box27686_5_gram873_run0 :=
  box27686_5_gram873_run0_eq

def box27686_5_gram873 : Tree 12 := .close 17 0x724142312130321043a742a721a7a273a37232712130321032a721a7a273a471a371
private theorem box27686_5_gram873_checked : box27686_5_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram871_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram873_run (by decide +kernel)

def box27686_5_gram871 : Tree 12 := .split 8 0x2130327070a2a05150315371a27375a1 1 7 (-51654193053204) box27686_5_gram872 box27686_5_gram873
private theorem box27686_5_gram871_checked : box27686_5_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram870_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram871_run box27686_5_gram871_left_eq box27686_5_gram871_right_eq box27686_5_gram872_checked box27686_5_gram873_checked

private def box27686_5_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram870_right.bind (run row27686Orientation.signs 32 0xa382a3728271826186212130321032a721a761a587a3a2738273a372a621a3212130321021a761a5a273a372a6212130321021a761a5a273a372a2713271213032a7a273a371))).map Grid.toRows)
private def box27686_5_gram874_run0 : Option (Grid 12) := box27686_5_gram874_run0Rows.map Grid.ofRows
private theorem box27686_5_gram874_run0_eq : (box27686_5_gram870_right.bind (run row27686Orientation.signs 32 0xa382a3728271826186212130321032a721a761a587a3a2738273a372a621a3212130321021a761a5a273a372a6212130321021a761a5a273a372a2713271213032a7a273a371)) = box27686_5_gram874_run0 := by decide +kernel

private def box27686_5_gram874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram874_run0.bind (run row27686Orientation.signs 3 0xa382a3728271))).map Grid.toRows)
private def box27686_5_gram874_run32 : Option (Grid 12) := box27686_5_gram874_run32Rows.map Grid.ofRows
private theorem box27686_5_gram874_run32_eq : (box27686_5_gram874_run0.bind (run row27686Orientation.signs 3 0xa382a3728271)) = box27686_5_gram874_run32 := by decide +kernel

private theorem box27686_5_gram874_run : box27686_5_gram870_right.bind (run row27686Orientation.signs 35 0xa382a3728271826186212130321032a721a761a587a3a2738273a372a621a3212130321021a761a5a273a372a6212130321021a761a5a273a372a2713271213032a7a273a371) = box27686_5_gram874_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa382a3728271826186212130321032a721a761a587a3a2738273a372a621a3212130321021a761a5a273a372a6212130321021a761a5a273a372a2713271213032a7a273a371 box27686_5_gram874_run0_eq (box27686_5_gram874_run32_eq)

def box27686_5_gram874 : Tree 12 := .close 35 0xa382a3728271826186212130321032a721a761a587a3a2738273a372a621a3212130321021a761a5a273a372a6212130321021a761a5a273a372a2713271213032a7a273a371
private theorem box27686_5_gram874_checked : box27686_5_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram870_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram874_run (by decide +kernel)

def box27686_5_gram870 : Tree 12 := .split 5 0x3270923032a7a3717031 1 10 (145956960933885) box27686_5_gram871 box27686_5_gram874
private theorem box27686_5_gram870_checked : box27686_5_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram869_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram870_run box27686_5_gram870_left_eq box27686_5_gram870_right_eq box27686_5_gram871_checked box27686_5_gram874_checked

private def box27686_5_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram869_right.bind (run row27686Orientation.signs 8 0x2130327032a7a2735073a37153717031))).map Grid.toRows)
private def box27686_5_gram875_run0 : Option (Grid 12) := box27686_5_gram875_run0Rows.map Grid.ofRows
private theorem box27686_5_gram875_run0_eq : (box27686_5_gram869_right.bind (run row27686Orientation.signs 8 0x2130327032a7a2735073a37153717031)) = box27686_5_gram875_run0 := by decide +kernel

private theorem box27686_5_gram875_run : box27686_5_gram869_right.bind (run row27686Orientation.signs 8 0x2130327032a7a2735073a37153717031) = box27686_5_gram875_run0 :=
  box27686_5_gram875_run0_eq

private def box27686_5_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram875_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram875_left : Option (Grid 12) := box27686_5_gram875_leftRows.map Grid.ofRows
private theorem box27686_5_gram875_left_eq : splitChild? row27686Orientation.signs box27686_5_gram875_run0 0 0 1 10 (145956960933885) false = box27686_5_gram875_left := by decide +kernel

private def box27686_5_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram875_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram875_right : Option (Grid 12) := box27686_5_gram875_rightRows.map Grid.ofRows
private theorem box27686_5_gram875_right_eq : splitChild? row27686Orientation.signs box27686_5_gram875_run0 0 0 1 10 (145956960933885) true = box27686_5_gram875_right := by decide +kernel

private def box27686_5_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram875_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a563758573a671967187617621213086b961a596759753a67196719571762198a03270a94095402130632032a761a58073975370a2a351a0515031a621213061a59143537170514031a62132a0954043a775a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_5_gram876_run0 : Option (Grid 12) := box27686_5_gram876_run0Rows.map Grid.ofRows
private theorem box27686_5_gram876_run0_eq : (box27686_5_gram875_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a563758573a671967187617621213086b961a596759753a67196719571762198a03270a94095402130632032a761a58073975370a2a351a0515031a621213061a59143537170514031a62132a0954043a775a154a1a471a371a271a051)) = box27686_5_gram876_run0 := by decide +kernel

private def box27686_5_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram876_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b686a563758573a671967187617621213086b961a596759753a67196719571))).map Grid.toRows)
private def box27686_5_gram876_run32 : Option (Grid 12) := box27686_5_gram876_run32Rows.map Grid.ofRows
private theorem box27686_5_gram876_run32_eq : (box27686_5_gram876_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b686a563758573a671967187617621213086b961a596759753a67196719571)) = box27686_5_gram876_run32 := by decide +kernel

private theorem box27686_5_gram876_run : box27686_5_gram875_left.bind (run row27686Orientation.signs 51 0x63b996b8b39898b686a563758573a671967187617621213086b961a596759753a67196719571762198a03270a94095402130632032a761a58073975370a2a351a0515031a621213061a59143537170514031a62132a0954043a775a154a1a471a371a271a051) = box27686_5_gram876_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b686a563758573a671967187617621213086b961a596759753a67196719571762198a03270a94095402130632032a761a58073975370a2a351a0515031a621213061a59143537170514031a62132a0954043a775a154a1a471a371a271a051 box27686_5_gram876_run0_eq (box27686_5_gram876_run32_eq)

def box27686_5_gram876 : Tree 12 := .close 51 0x63b996b8b39898b686a563758573a671967187617621213086b961a596759753a67196719571762198a03270a94095402130632032a761a58073975370a2a351a0515031a621213061a59143537170514031a62132a0954043a775a154a1a471a371a271a051
private theorem box27686_5_gram876_checked : box27686_5_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram875_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram876_run (by decide +kernel)

private def box27686_5_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram875_right.bind (run row27686Orientation.signs 21 0x724142312130321043a732a721a7a273a372a351532132a0213042a732a7527375a1a471a271a351a051))).map Grid.toRows)
private def box27686_5_gram877_run0 : Option (Grid 12) := box27686_5_gram877_run0Rows.map Grid.ofRows
private theorem box27686_5_gram877_run0_eq : (box27686_5_gram875_right.bind (run row27686Orientation.signs 21 0x724142312130321043a732a721a7a273a372a351532132a0213042a732a7527375a1a471a271a351a051)) = box27686_5_gram877_run0 := by decide +kernel

private theorem box27686_5_gram877_run : box27686_5_gram875_right.bind (run row27686Orientation.signs 21 0x724142312130321043a732a721a7a273a372a351532132a0213042a732a7527375a1a471a271a351a051) = box27686_5_gram877_run0 :=
  box27686_5_gram877_run0_eq

def box27686_5_gram877 : Tree 12 := .close 21 0x724142312130321043a732a721a7a273a372a351532132a0213042a732a7527375a1a471a271a351a051
private theorem box27686_5_gram877_checked : box27686_5_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram875_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram877_run (by decide +kernel)

def box27686_5_gram875 : Tree 12 := .split 8 0x2130327032a7a2735073a37153717031 1 10 (145956960933885) box27686_5_gram876 box27686_5_gram877
private theorem box27686_5_gram875_checked : box27686_5_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram869_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram875_run box27686_5_gram875_left_eq box27686_5_gram875_right_eq box27686_5_gram876_checked box27686_5_gram877_checked

def box27686_5_gram869 : Tree 12 := .split 4 0x705161a5507375a1 3 7 (96085928685271) box27686_5_gram870 box27686_5_gram875
private theorem box27686_5_gram869_checked : box27686_5_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram857_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram869_run box27686_5_gram869_left_eq box27686_5_gram869_right_eq box27686_5_gram870_checked box27686_5_gram875_checked

def box27686_5_gram857 : Tree 12 := .split 4 0x9541547175a17031 1 10 (134169114948800) box27686_5_gram858 box27686_5_gram869
theorem box27686_5_gram857_checked : box27686_5_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram856_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram857_run box27686_5_gram857_left_eq box27686_5_gram857_right_eq box27686_5_gram858_checked box27686_5_gram869_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
