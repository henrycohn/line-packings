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
private theorem box27686_29_gram393_run : box27686_29_gram392_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram392_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram392_left

private def box27686_29_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram392_left 0 0 1 7 (-96827986068340) false).map Grid.toRows)
private def box27686_29_gram393_left : Option (Grid 12) := box27686_29_gram393_leftRows.map Grid.ofRows
private theorem box27686_29_gram393_left_eq : splitChild? row27686Orientation.signs box27686_29_gram392_left 0 0 1 7 (-96827986068340) false = box27686_29_gram393_left := by decide +kernel

private def box27686_29_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram392_left 0 0 1 7 (-96827986068340) true).map Grid.toRows)
private def box27686_29_gram393_right : Option (Grid 12) := box27686_29_gram393_rightRows.map Grid.ofRows
private theorem box27686_29_gram393_right_eq : splitChild? row27686Orientation.signs box27686_29_gram392_left 0 0 1 7 (-96827986068340) true = box27686_29_gram393_right := by decide +kernel

private def box27686_29_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram393_left.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471))).map Grid.toRows)
private def box27686_29_gram394_run0 : Option (Grid 12) := box27686_29_gram394_run0Rows.map Grid.ofRows
private theorem box27686_29_gram394_run0_eq : (box27686_29_gram393_left.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471)) = box27686_29_gram394_run0 := by decide +kernel

private theorem box27686_29_gram394_run : box27686_29_gram393_left.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471) = box27686_29_gram394_run0 :=
  box27686_29_gram394_run0_eq

private def box27686_29_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram394_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
private def box27686_29_gram394_left : Option (Grid 12) := box27686_29_gram394_leftRows.map Grid.ofRows
private theorem box27686_29_gram394_left_eq : splitChild? row27686Orientation.signs box27686_29_gram394_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram394_left := by decide +kernel

private def box27686_29_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram394_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
private def box27686_29_gram394_right : Option (Grid 12) := box27686_29_gram394_rightRows.map Grid.ofRows
private theorem box27686_29_gram394_right_eq : splitChild? row27686Orientation.signs box27686_29_gram394_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram394_right := by decide +kernel

private def box27686_29_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram394_left.bind (run row27686Orientation.signs 22 0x987387a197317184917481748493978387a184a184719741981084738173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_29_gram395_run0 : Option (Grid 12) := box27686_29_gram395_run0Rows.map Grid.ofRows
private theorem box27686_29_gram395_run0_eq : (box27686_29_gram394_left.bind (run row27686Orientation.signs 22 0x987387a197317184917481748493978387a184a184719741981084738173807387a187a39143a37143717031)) = box27686_29_gram395_run0 := by decide +kernel

private theorem box27686_29_gram395_run : box27686_29_gram394_left.bind (run row27686Orientation.signs 22 0x987387a197317184917481748493978387a184a184719741981084738173807387a187a39143a37143717031) = box27686_29_gram395_run0 :=
  box27686_29_gram395_run0_eq

def box27686_29_gram395 : Tree 12 := .close 22 0x987387a197317184917481748493978387a184a184719741981084738173807387a187a39143a37143717031
private theorem box27686_29_gram395_checked : box27686_29_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram394_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram395_run (by decide +kernel)

private def box27686_29_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram394_right.bind (run row27686Orientation.signs 11 0x97319174978387a198108173807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram396_run0 : Option (Grid 12) := box27686_29_gram396_run0Rows.map Grid.ofRows
private theorem box27686_29_gram396_run0_eq : (box27686_29_gram394_right.bind (run row27686Orientation.signs 11 0x97319174978387a198108173807387a187a3a3717031)) = box27686_29_gram396_run0 := by decide +kernel

private theorem box27686_29_gram396_run : box27686_29_gram394_right.bind (run row27686Orientation.signs 11 0x97319174978387a198108173807387a187a3a3717031) = box27686_29_gram396_run0 :=
  box27686_29_gram396_run0_eq

def box27686_29_gram396 : Tree 12 := .close 11 0x97319174978387a198108173807387a187a3a3717031
private theorem box27686_29_gram396_checked : box27686_29_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram394_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram396_run (by decide +kernel)

def box27686_29_gram394 : Tree 12 := .split 6 0x91434371437575a154a1a471 3 7 (-13858654528021) box27686_29_gram395 box27686_29_gram396
private theorem box27686_29_gram394_checked : box27686_29_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram393_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram394_run box27686_29_gram394_left_eq box27686_29_gram394_right_eq box27686_29_gram395_checked box27686_29_gram396_checked

private def box27686_29_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram393_right.bind (run row27686Orientation.signs 26 0x817387a18493817387a1984084938173807387a1847198318473817387a18173914387a14371437587a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram397_run0 : Option (Grid 12) := box27686_29_gram397_run0Rows.map Grid.ofRows
private theorem box27686_29_gram397_run0_eq : (box27686_29_gram393_right.bind (run row27686Orientation.signs 26 0x817387a18493817387a1984084938173807387a1847198318473817387a18173914387a14371437587a375a154a1a471a3717031)) = box27686_29_gram397_run0 := by decide +kernel

private theorem box27686_29_gram397_run : box27686_29_gram393_right.bind (run row27686Orientation.signs 26 0x817387a18493817387a1984084938173807387a1847198318473817387a18173914387a14371437587a375a154a1a471a3717031) = box27686_29_gram397_run0 :=
  box27686_29_gram397_run0_eq

private def box27686_29_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram397_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
private def box27686_29_gram397_left : Option (Grid 12) := box27686_29_gram397_leftRows.map Grid.ofRows
private theorem box27686_29_gram397_left_eq : splitChild? row27686Orientation.signs box27686_29_gram397_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram397_left := by decide +kernel

private def box27686_29_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram397_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
private def box27686_29_gram397_right : Option (Grid 12) := box27686_29_gram397_rightRows.map Grid.ofRows
private theorem box27686_29_gram397_right_eq : splitChild? row27686Orientation.signs box27686_29_gram397_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram397_right := by decide +kernel

private def box27686_29_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram397_left.bind (run row27686Orientation.signs 32 0x327070949174978390839873817387a18741817387a180918741b083817387a18741817387a187419731b19491749783817387a18741973140318493817343717031))).map Grid.toRows)
private def box27686_29_gram398_run0 : Option (Grid 12) := box27686_29_gram398_run0Rows.map Grid.ofRows
private theorem box27686_29_gram398_run0_eq : (box27686_29_gram397_left.bind (run row27686Orientation.signs 32 0x327070949174978390839873817387a18741817387a180918741b083817387a18741817387a187419731b19491749783817387a18741973140318493817343717031)) = box27686_29_gram398_run0 := by decide +kernel

private def box27686_29_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram398_run0.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
private def box27686_29_gram398_run32 : Option (Grid 12) := box27686_29_gram398_run32Rows.map Grid.ofRows
private theorem box27686_29_gram398_run32_eq : (box27686_29_gram398_run0.bind (run row27686Orientation.signs 1 0x3270)) = box27686_29_gram398_run32 := by decide +kernel

private theorem box27686_29_gram398_run : box27686_29_gram397_left.bind (run row27686Orientation.signs 33 0x327070949174978390839873817387a18741817387a180918741b083817387a18741817387a187419731b19491749783817387a18741973140318493817343717031) = box27686_29_gram398_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x327070949174978390839873817387a18741817387a180918741b083817387a18741817387a187419731b19491749783817387a18741973140318493817343717031 box27686_29_gram398_run0_eq (box27686_29_gram398_run32_eq)

private def box27686_29_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram398_run32 0 0 1 7 (-85577842500924) false).map Grid.toRows)
private def box27686_29_gram398_left : Option (Grid 12) := box27686_29_gram398_leftRows.map Grid.ofRows
private theorem box27686_29_gram398_left_eq : splitChild? row27686Orientation.signs box27686_29_gram398_run32 0 0 1 7 (-85577842500924) false = box27686_29_gram398_left := by decide +kernel

private def box27686_29_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram398_run32 0 0 1 7 (-85577842500924) true).map Grid.toRows)
private def box27686_29_gram398_right : Option (Grid 12) := box27686_29_gram398_rightRows.map Grid.ofRows
private theorem box27686_29_gram398_right_eq : splitChild? row27686Orientation.signs box27686_29_gram398_run32 0 0 1 7 (-85577842500924) true = box27686_29_gram398_right := by decide +kernel

private def box27686_29_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram398_left.bind (run row27686Orientation.signs 12 0xa871873171a881a77194817484939783917387a143718741))).map Grid.toRows)
private def box27686_29_gram399_run0 : Option (Grid 12) := box27686_29_gram399_run0Rows.map Grid.ofRows
private theorem box27686_29_gram399_run0_eq : (box27686_29_gram398_left.bind (run row27686Orientation.signs 12 0xa871873171a881a77194817484939783917387a143718741)) = box27686_29_gram399_run0 := by decide +kernel

private theorem box27686_29_gram399_run : box27686_29_gram398_left.bind (run row27686Orientation.signs 12 0xa871873171a881a77194817484939783917387a143718741) = box27686_29_gram399_run0 :=
  box27686_29_gram399_run0_eq

def box27686_29_gram399 : Tree 12 := .close 12 0xa871873171a881a77194817484939783917387a143718741
private theorem box27686_29_gram399_checked : box27686_29_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram398_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram399_run (by decide +kernel)

private def box27686_29_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram398_right.bind (run row27686Orientation.signs 32 0x21b8b19821b6b265b165b284917497839873b5738273527381736152b732753287a1b7814281847187419731b49021303210b398b198b098428752b6b265b284b0849174978390839873b5738273527381732173807387a18091b781b4814281847153718741973142314031823021303210b398b198b794b1849174849397839873827391738173217387a175a18091847143718741973170312130))).map Grid.toRows)
private def box27686_29_gram400_run0 : Option (Grid 12) := box27686_29_gram400_run0Rows.map Grid.ofRows
private theorem box27686_29_gram400_run0_eq : (box27686_29_gram398_right.bind (run row27686Orientation.signs 32 0x21b8b19821b6b265b165b284917497839873b5738273527381736152b732753287a1b7814281847187419731b49021303210b398b198b098428752b6b265b284b0849174978390839873b5738273527381732173807387a18091b781b4814281847153718741973142314031823021303210b398b198b794b1849174849397839873827391738173217387a175a18091847143718741973170312130)) = box27686_29_gram400_run0 := by decide +kernel

private def box27686_29_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram400_run0.bind (run row27686Orientation.signs 32 0x21b8b19821b6b265b165b284917497839873b5738273527381736152b732753287a1b7814281847187419731b49021303210b398b198b098428752b6b265b284b0849174978390839873b5738273527381732173807387a18091b781))).map Grid.toRows)
private def box27686_29_gram400_run32 : Option (Grid 12) := box27686_29_gram400_run32Rows.map Grid.ofRows
private theorem box27686_29_gram400_run32_eq : (box27686_29_gram400_run0.bind (run row27686Orientation.signs 32 0x21b8b19821b6b265b165b284917497839873b5738273527381736152b732753287a1b7814281847187419731b49021303210b398b198b098428752b6b265b284b0849174978390839873b5738273527381732173807387a18091b781)) = box27686_29_gram400_run32 := by decide +kernel

private def box27686_29_gram400_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram400_run32.bind (run row27686Orientation.signs 14 0x21b8b19821b6b265b165b284917497839873b5738273527381736152))).map Grid.toRows)
private def box27686_29_gram400_run64 : Option (Grid 12) := box27686_29_gram400_run64Rows.map Grid.ofRows
private theorem box27686_29_gram400_run64_eq : (box27686_29_gram400_run32.bind (run row27686Orientation.signs 14 0x21b8b19821b6b265b165b284917497839873b5738273527381736152)) = box27686_29_gram400_run64 := by decide +kernel

private theorem box27686_29_gram400_run : box27686_29_gram398_right.bind (run row27686Orientation.signs 78 0x21b8b19821b6b265b165b284917497839873b5738273527381736152b732753287a1b7814281847187419731b49021303210b398b198b098428752b6b265b284b0849174978390839873b5738273527381732173807387a18091b781b4814281847153718741973142314031823021303210b398b198b794b1849174849397839873827391738173217387a175a18091847143718741973170312130) = box27686_29_gram400_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x21b8b19821b6b265b165b284917497839873b5738273527381736152b732753287a1b7814281847187419731b49021303210b398b198b098428752b6b265b284b0849174978390839873b5738273527381732173807387a18091b781b4814281847153718741973142314031823021303210b398b198b794b1849174849397839873827391738173217387a175a18091847143718741973170312130 box27686_29_gram400_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x21b8b19821b6b265b165b284917497839873b5738273527381736152b732753287a1b7814281847187419731b49021303210b398b198b098428752b6b265b284b0849174978390839873b5738273527381732173807387a18091b781 box27686_29_gram400_run32_eq (box27686_29_gram400_run64_eq))

def box27686_29_gram400 : Tree 12 := .close 78 0x21b8b19821b6b265b165b284917497839873b5738273527381736152b732753287a1b7814281847187419731b49021303210b398b198b098428752b6b265b284b0849174978390839873b5738273527381732173807387a18091b781b4814281847153718741973142314031823021303210b398b198b794b1849174849397839873827391738173217387a175a18091847143718741973170312130
private theorem box27686_29_gram400_checked : box27686_29_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram398_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram400_run (by decide +kernel)

def box27686_29_gram398 : Tree 12 := .split 33 0x327070949174978390839873817387a18741817387a180918741b083817387a18741817387a187419731b19491749783817387a18741973140318493817343717031 1 7 (-85577842500924) box27686_29_gram399 box27686_29_gram400
private theorem box27686_29_gram398_checked : box27686_29_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram397_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram398_run box27686_29_gram398_left_eq box27686_29_gram398_right_eq box27686_29_gram399_checked box27686_29_gram400_checked

private def box27686_29_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram397_right.bind (run row27686Orientation.signs 32 0x705275a1703150a952b6b26571949783a083908370839873b5739573b2735273917380735073b75387a175a18091a981b781a9719571a371537197313270b398b1987194917487939783708398739173817387a175a1809197317031b79471949174879397839173817387a1973171949174879397839173817387a1874197319174b1939783817387a187419731957491749783817387a1))).map Grid.toRows)
private def box27686_29_gram401_run0 : Option (Grid 12) := box27686_29_gram401_run0Rows.map Grid.ofRows
private theorem box27686_29_gram401_run0_eq : (box27686_29_gram397_right.bind (run row27686Orientation.signs 32 0x705275a1703150a952b6b26571949783a083908370839873b5739573b2735273917380735073b75387a175a18091a981b781a9719571a371537197313270b398b1987194917487939783708398739173817387a175a1809197317031b79471949174879397839173817387a1973171949174879397839173817387a1874197319174b1939783817387a187419731957491749783817387a1)) = box27686_29_gram401_run0 := by decide +kernel

private def box27686_29_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram401_run0.bind (run row27686Orientation.signs 32 0x705275a1703150a952b6b26571949783a083908370839873b5739573b2735273917380735073b75387a175a18091a981b781a9719571a371537197313270b398b1987194917487939783708398739173817387a175a18091))).map Grid.toRows)
private def box27686_29_gram401_run32 : Option (Grid 12) := box27686_29_gram401_run32Rows.map Grid.ofRows
private theorem box27686_29_gram401_run32_eq : (box27686_29_gram401_run0.bind (run row27686Orientation.signs 32 0x705275a1703150a952b6b26571949783a083908370839873b5739573b2735273917380735073b75387a175a18091a981b781a9719571a371537197313270b398b1987194917487939783708398739173817387a175a18091)) = box27686_29_gram401_run32 := by decide +kernel

private def box27686_29_gram401_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram401_run32.bind (run row27686Orientation.signs 12 0x705275a1703150a952b6b26571949783a083908370839873))).map Grid.toRows)
private def box27686_29_gram401_run64 : Option (Grid 12) := box27686_29_gram401_run64Rows.map Grid.ofRows
private theorem box27686_29_gram401_run64_eq : (box27686_29_gram401_run32.bind (run row27686Orientation.signs 12 0x705275a1703150a952b6b26571949783a083908370839873)) = box27686_29_gram401_run64 := by decide +kernel

private theorem box27686_29_gram401_run : box27686_29_gram397_right.bind (run row27686Orientation.signs 76 0x705275a1703150a952b6b26571949783a083908370839873b5739573b2735273917380735073b75387a175a18091a981b781a9719571a371537197313270b398b1987194917487939783708398739173817387a175a1809197317031b79471949174879397839173817387a1973171949174879397839173817387a1874197319174b1939783817387a187419731957491749783817387a1) = box27686_29_gram401_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x705275a1703150a952b6b26571949783a083908370839873b5739573b2735273917380735073b75387a175a18091a981b781a9719571a371537197313270b398b1987194917487939783708398739173817387a175a1809197317031b79471949174879397839173817387a1973171949174879397839173817387a1874197319174b1939783817387a187419731957491749783817387a1 box27686_29_gram401_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x705275a1703150a952b6b26571949783a083908370839873b5739573b2735273917380735073b75387a175a18091a981b781a9719571a371537197313270b398b1987194917487939783708398739173817387a175a18091 box27686_29_gram401_run32_eq (box27686_29_gram401_run64_eq))

def box27686_29_gram401 : Tree 12 := .close 76 0x705275a1703150a952b6b26571949783a083908370839873b5739573b2735273917380735073b75387a175a18091a981b781a9719571a371537197313270b398b1987194917487939783708398739173817387a175a1809197317031b79471949174879397839173817387a1973171949174879397839173817387a1874197319174b1939783817387a187419731957491749783817387a1
private theorem box27686_29_gram401_checked : box27686_29_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram397_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram401_run (by decide +kernel)

def box27686_29_gram397 : Tree 12 := .split 26 0x817387a18493817387a1984084938173807387a1847198318473817387a18173914387a14371437587a375a154a1a471a3717031 3 7 (-13858654528021) box27686_29_gram398 box27686_29_gram401
private theorem box27686_29_gram397_checked : box27686_29_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram393_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram397_run box27686_29_gram397_left_eq box27686_29_gram397_right_eq box27686_29_gram398_checked box27686_29_gram401_checked

def box27686_29_gram393 : Tree 12 := .split 0 0x0 1 7 (-96827986068340) box27686_29_gram394 box27686_29_gram397
theorem box27686_29_gram393_checked : box27686_29_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram392_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram393_run box27686_29_gram393_left_eq box27686_29_gram393_right_eq box27686_29_gram394_checked box27686_29_gram397_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
