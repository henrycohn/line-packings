module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram1595_run : box27686_22_gram1581_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1581_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1581_right

private def box27686_22_gram1595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1581_right 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram1595_left : Option (Grid 12) := box27686_22_gram1595_leftRows.map Grid.ofRows
private theorem box27686_22_gram1595_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1581_right 0 0 1 7 (-59722300216938) false = box27686_22_gram1595_left := by decide +kernel

private def box27686_22_gram1595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1581_right 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram1595_right : Option (Grid 12) := box27686_22_gram1595_rightRows.map Grid.ofRows
private theorem box27686_22_gram1595_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1581_right 0 0 1 7 (-59722300216938) true = box27686_22_gram1595_right := by decide +kernel

private def box27686_22_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1595_left.bind (run row27686Orientation.signs 17 0x849398408493984091404031327084a787a380a3a0739143a4718471a37143717031))).map Grid.toRows)
private def box27686_22_gram1596_run0 : Option (Grid 12) := box27686_22_gram1596_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1596_run0_eq : (box27686_22_gram1595_left.bind (run row27686Orientation.signs 17 0x849398408493984091404031327084a787a380a3a0739143a4718471a37143717031)) = box27686_22_gram1596_run0 := by decide +kernel

private theorem box27686_22_gram1596_run : box27686_22_gram1595_left.bind (run row27686Orientation.signs 17 0x849398408493984091404031327084a787a380a3a0739143a4718471a37143717031) = box27686_22_gram1596_run0 :=
  box27686_22_gram1596_run0_eq

private def box27686_22_gram1596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1596_run0 0 0 1 10 (127918485426350) false).map Grid.toRows)
private def box27686_22_gram1596_left : Option (Grid 12) := box27686_22_gram1596_leftRows.map Grid.ofRows
private theorem box27686_22_gram1596_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1596_run0 0 0 1 10 (127918485426350) false = box27686_22_gram1596_left := by decide +kernel

private def box27686_22_gram1596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1596_run0 0 0 1 10 (127918485426350) true).map Grid.toRows)
private def box27686_22_gram1596_right : Option (Grid 12) := box27686_22_gram1596_rightRows.map Grid.ofRows
private theorem box27686_22_gram1596_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1596_run0 0 0 1 10 (127918485426350) true = box27686_22_gram1596_right := by decide +kernel

private def box27686_22_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1596_left.bind (run row27686Orientation.signs 32 0xb39891749783807387a1847187419031984081939173807384718741903198409174978387a181939173807391749783637287a18193917376536372917497837653637287a18193984084a1819398408493527380737653637284715371984084a787a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram1597_run0 : Option (Grid 12) := box27686_22_gram1597_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1597_run0_eq : (box27686_22_gram1596_left.bind (run row27686Orientation.signs 32 0xb39891749783807387a1847187419031984081939173807384718741903198409174978387a181939173807391749783637287a18193917376536372917497837653637287a18193984084a1819398408493527380737653637284715371984084a787a380a3a07387a175a1a471a371)) = box27686_22_gram1597_run0 := by decide +kernel

private def box27686_22_gram1597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1597_run0.bind (run row27686Orientation.signs 24 0xb39891749783807387a1847187419031984081939173807384718741903198409174978387a181939173807391749783))).map Grid.toRows)
private def box27686_22_gram1597_run32 : Option (Grid 12) := box27686_22_gram1597_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1597_run32_eq : (box27686_22_gram1597_run0.bind (run row27686Orientation.signs 24 0xb39891749783807387a1847187419031984081939173807384718741903198409174978387a181939173807391749783)) = box27686_22_gram1597_run32 := by decide +kernel

private theorem box27686_22_gram1597_run : box27686_22_gram1596_left.bind (run row27686Orientation.signs 56 0xb39891749783807387a1847187419031984081939173807384718741903198409174978387a181939173807391749783637287a18193917376536372917497837653637287a18193984084a1819398408493527380737653637284715371984084a787a380a3a07387a175a1a471a371) = box27686_22_gram1597_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb39891749783807387a1847187419031984081939173807384718741903198409174978387a181939173807391749783637287a18193917376536372917497837653637287a18193984084a1819398408493527380737653637284715371984084a787a380a3a07387a175a1a471a371 box27686_22_gram1597_run0_eq (box27686_22_gram1597_run32_eq)

private def box27686_22_gram1597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1597_run32 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1597_left : Option (Grid 12) := box27686_22_gram1597_leftRows.map Grid.ofRows
private theorem box27686_22_gram1597_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1597_run32 0 0 3 7 (59900810191492) false = box27686_22_gram1597_left := by decide +kernel

private def box27686_22_gram1597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1597_run32 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1597_right : Option (Grid 12) := box27686_22_gram1597_rightRows.map Grid.ofRows
private theorem box27686_22_gram1597_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1597_run32 0 0 3 7 (59900810191492) true = box27686_22_gram1597_right := by decide +kernel

private def box27686_22_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1597_left.bind (run row27686Orientation.signs 32 0x76b3b753b792b56263527632b28163b996b8b398b19852b6b26592a38193b573b273a27382735273b78187419731862192a03270a9409840b398b19861a5b1849174b79384938193a9839783b1838273917321738073a65363528471a37153714371703132709840))).map Grid.toRows)
private def box27686_22_gram1598_run0 : Option (Grid 12) := box27686_22_gram1598_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1598_run0_eq : (box27686_22_gram1597_left.bind (run row27686Orientation.signs 32 0x76b3b753b792b56263527632b28163b996b8b398b19852b6b26592a38193b573b273a27382735273b78187419731862192a03270a9409840b398b19861a5b1849174b79384938193a9839783b1838273917321738073a65363528471a37153714371703132709840)) = box27686_22_gram1598_run0 := by decide +kernel

private def box27686_22_gram1598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1598_run0.bind (run row27686Orientation.signs 20 0x76b3b753b792b56263527632b28163b996b8b398b19852b6b26592a38193b573b273a27382735273))).map Grid.toRows)
private def box27686_22_gram1598_run32 : Option (Grid 12) := box27686_22_gram1598_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1598_run32_eq : (box27686_22_gram1598_run0.bind (run row27686Orientation.signs 20 0x76b3b753b792b56263527632b28163b996b8b398b19852b6b26592a38193b573b273a27382735273)) = box27686_22_gram1598_run32 := by decide +kernel

private theorem box27686_22_gram1598_run : box27686_22_gram1597_left.bind (run row27686Orientation.signs 52 0x76b3b753b792b56263527632b28163b996b8b398b19852b6b26592a38193b573b273a27382735273b78187419731862192a03270a9409840b398b19861a5b1849174b79384938193a9839783b1838273917321738073a65363528471a37153714371703132709840) = box27686_22_gram1598_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x76b3b753b792b56263527632b28163b996b8b398b19852b6b26592a38193b573b273a27382735273b78187419731862192a03270a9409840b398b19861a5b1849174b79384938193a9839783b1838273917321738073a65363528471a37153714371703132709840 box27686_22_gram1598_run0_eq (box27686_22_gram1598_run32_eq)

def box27686_22_gram1598 : Tree 12 := .close 52 0x76b3b753b792b56263527632b28163b996b8b398b19852b6b26592a38193b573b273a27382735273b78187419731862192a03270a9409840b398b19861a5b1849174b79384938193a9839783b1838273917321738073a65363528471a37153714371703132709840
private theorem box27686_22_gram1598_checked : box27686_22_gram1598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1597_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1598_run (by decide +kernel)

private def box27686_22_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1597_right.bind (run row27686Orientation.signs 32 0x76b3b753b792b56263527632b281973192a063b996b8b2a8b398b198b265b184917497839873b573a2738273527387a1ba81b78187419731903186213270a940b398b19861a59174b79384938193a9839783b183827391732173a073a6536352a37153714371703132709840))).map Grid.toRows)
private def box27686_22_gram1599_run0 : Option (Grid 12) := box27686_22_gram1599_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1599_run0_eq : (box27686_22_gram1597_right.bind (run row27686Orientation.signs 32 0x76b3b753b792b56263527632b281973192a063b996b8b2a8b398b198b265b184917497839873b573a2738273527387a1ba81b78187419731903186213270a940b398b19861a59174b79384938193a9839783b183827391732173a073a6536352a37153714371703132709840)) = box27686_22_gram1599_run0 := by decide +kernel

private def box27686_22_gram1599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1599_run0.bind (run row27686Orientation.signs 22 0x76b3b753b792b56263527632b281973192a063b996b8b2a8b398b198b265b184917497839873b573a2738273))).map Grid.toRows)
private def box27686_22_gram1599_run32 : Option (Grid 12) := box27686_22_gram1599_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1599_run32_eq : (box27686_22_gram1599_run0.bind (run row27686Orientation.signs 22 0x76b3b753b792b56263527632b281973192a063b996b8b2a8b398b198b265b184917497839873b573a2738273)) = box27686_22_gram1599_run32 := by decide +kernel

private theorem box27686_22_gram1599_run : box27686_22_gram1597_right.bind (run row27686Orientation.signs 54 0x76b3b753b792b56263527632b281973192a063b996b8b2a8b398b198b265b184917497839873b573a2738273527387a1ba81b78187419731903186213270a940b398b19861a59174b79384938193a9839783b183827391732173a073a6536352a37153714371703132709840) = box27686_22_gram1599_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x76b3b753b792b56263527632b281973192a063b996b8b2a8b398b198b265b184917497839873b573a2738273527387a1ba81b78187419731903186213270a940b398b19861a59174b79384938193a9839783b183827391732173a073a6536352a37153714371703132709840 box27686_22_gram1599_run0_eq (box27686_22_gram1599_run32_eq)

def box27686_22_gram1599 : Tree 12 := .close 54 0x76b3b753b792b56263527632b281973192a063b996b8b2a8b398b198b265b184917497839873b573a2738273527387a1ba81b78187419731903186213270a940b398b19861a59174b79384938193a9839783b183827391732173a073a6536352a37153714371703132709840
private theorem box27686_22_gram1599_checked : box27686_22_gram1599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1597_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1599_run (by decide +kernel)

def box27686_22_gram1597 : Tree 12 := .split 56 0xb39891749783807387a1847187419031984081939173807384718741903198409174978387a181939173807391749783637287a18193917376536372917497837653637287a18193984084a1819398408493527380737653637284715371984084a787a380a3a07387a175a1a471a371 3 7 (59900810191492) box27686_22_gram1598 box27686_22_gram1599
private theorem box27686_22_gram1597_checked : box27686_22_gram1597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1596_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1597_run box27686_22_gram1597_left_eq box27686_22_gram1597_right_eq box27686_22_gram1598_checked box27686_22_gram1599_checked

private def box27686_22_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1596_right.bind (run row27686Orientation.signs 6 0x984084a787a375a1a471a371))).map Grid.toRows)
private def box27686_22_gram1600_run0 : Option (Grid 12) := box27686_22_gram1600_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1600_run0_eq : (box27686_22_gram1596_right.bind (run row27686Orientation.signs 6 0x984084a787a375a1a471a371)) = box27686_22_gram1600_run0 := by decide +kernel

private theorem box27686_22_gram1600_run : box27686_22_gram1596_right.bind (run row27686Orientation.signs 6 0x984084a787a375a1a471a371) = box27686_22_gram1600_run0 :=
  box27686_22_gram1600_run0_eq

private def box27686_22_gram1600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1600_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1600_left : Option (Grid 12) := box27686_22_gram1600_leftRows.map Grid.ofRows
private theorem box27686_22_gram1600_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1600_run0 0 0 3 7 (59900810191492) false = box27686_22_gram1600_left := by decide +kernel

private def box27686_22_gram1600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1600_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1600_right : Option (Grid 12) := box27686_22_gram1600_rightRows.map Grid.ofRows
private theorem box27686_22_gram1600_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1600_run0 0 0 3 7 (59900810191492) true = box27686_22_gram1600_right := by decide +kernel

private def box27686_22_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1600_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984096b861a581938471a621862198409740914061a58493819397839873a273827321738073a653765391439043635282a18471403132709840974084a743a787a384935273217380736372a37153714371973170313270))).map Grid.toRows)
private def box27686_22_gram1601_run0 : Option (Grid 12) := box27686_22_gram1601_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1601_run0_eq : (box27686_22_gram1600_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984096b861a581938471a621862198409740914061a58493819397839873a273827321738073a653765391439043635282a18471403132709840974084a743a787a384935273217380736372a37153714371973170313270)) = box27686_22_gram1601_run0 := by decide +kernel

private def box27686_22_gram1601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1601_run0.bind (run row27686Orientation.signs 17 0x96b898b6967186217621984096b861a581938471a621862198409740914061a58493))).map Grid.toRows)
private def box27686_22_gram1601_run32 : Option (Grid 12) := box27686_22_gram1601_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1601_run32_eq : (box27686_22_gram1601_run0.bind (run row27686Orientation.signs 17 0x96b898b6967186217621984096b861a581938471a621862198409740914061a58493)) = box27686_22_gram1601_run32 := by decide +kernel

private theorem box27686_22_gram1601_run : box27686_22_gram1600_left.bind (run row27686Orientation.signs 49 0x96b898b6967186217621984096b861a581938471a621862198409740914061a58493819397839873a273827321738073a653765391439043635282a18471403132709840974084a743a787a384935273217380736372a37153714371973170313270) = box27686_22_gram1601_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b898b6967186217621984096b861a581938471a621862198409740914061a58493819397839873a273827321738073a653765391439043635282a18471403132709840974084a743a787a384935273217380736372a37153714371973170313270 box27686_22_gram1601_run0_eq (box27686_22_gram1601_run32_eq)

def box27686_22_gram1601 : Tree 12 := .close 49 0x96b898b6967186217621984096b861a581938471a621862198409740914061a58493819397839873a273827321738073a653765391439043635282a18471403132709840974084a743a787a384935273217380736372a37153714371973170313270
private theorem box27686_22_gram1601_checked : box27686_22_gram1601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1600_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1601_run (by decide +kernel)

private def box27686_22_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1600_right.bind (run row27686Orientation.signs 32 0x862186b996b898b66175967186217621984096b861a581938471a62186219840974061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a371537170313270))).map Grid.toRows)
private def box27686_22_gram1602_run0 : Option (Grid 12) := box27686_22_gram1602_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1602_run0_eq : (box27686_22_gram1600_right.bind (run row27686Orientation.signs 32 0x862186b996b898b66175967186217621984096b861a581938471a62186219840974061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a371537170313270)) = box27686_22_gram1602_run0 := by decide +kernel

private def box27686_22_gram1602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1602_run0.bind (run row27686Orientation.signs 14 0x862186b996b898b66175967186217621984096b861a581938471a621))).map Grid.toRows)
private def box27686_22_gram1602_run32 : Option (Grid 12) := box27686_22_gram1602_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1602_run32_eq : (box27686_22_gram1602_run0.bind (run row27686Orientation.signs 14 0x862186b996b898b66175967186217621984096b861a581938471a621)) = box27686_22_gram1602_run32 := by decide +kernel

private theorem box27686_22_gram1602_run : box27686_22_gram1600_right.bind (run row27686Orientation.signs 46 0x862186b996b898b66175967186217621984096b861a581938471a62186219840974061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a371537170313270) = box27686_22_gram1602_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862186b996b898b66175967186217621984096b861a581938471a62186219840974061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a371537170313270 box27686_22_gram1602_run0_eq (box27686_22_gram1602_run32_eq)

def box27686_22_gram1602 : Tree 12 := .close 46 0x862186b996b898b66175967186217621984096b861a581938471a62186219840974061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a371537170313270
private theorem box27686_22_gram1602_checked : box27686_22_gram1602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1600_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1602_run (by decide +kernel)

def box27686_22_gram1600 : Tree 12 := .split 6 0x984084a787a375a1a471a371 3 7 (59900810191492) box27686_22_gram1601 box27686_22_gram1602
private theorem box27686_22_gram1600_checked : box27686_22_gram1600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1596_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1600_run box27686_22_gram1600_left_eq box27686_22_gram1600_right_eq box27686_22_gram1601_checked box27686_22_gram1602_checked

def box27686_22_gram1596 : Tree 12 := .split 17 0x849398408493984091404031327084a787a380a3a0739143a4718471a37143717031 1 10 (127918485426350) box27686_22_gram1597 box27686_22_gram1600
private theorem box27686_22_gram1596_checked : box27686_22_gram1596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1595_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1596_run box27686_22_gram1596_left_eq box27686_22_gram1596_right_eq box27686_22_gram1597_checked box27686_22_gram1600_checked

private def box27686_22_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1595_right.bind (run row27686Orientation.signs 7 0x637250315371327075a143717031))).map Grid.toRows)
private def box27686_22_gram1603_run0 : Option (Grid 12) := box27686_22_gram1603_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1603_run0_eq : (box27686_22_gram1595_right.bind (run row27686Orientation.signs 7 0x637250315371327075a143717031)) = box27686_22_gram1603_run0 := by decide +kernel

private theorem box27686_22_gram1603_run : box27686_22_gram1595_right.bind (run row27686Orientation.signs 7 0x637250315371327075a143717031) = box27686_22_gram1603_run0 :=
  box27686_22_gram1603_run0_eq

private def box27686_22_gram1603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1603_run0 0 0 1 10 (127918485426350) false).map Grid.toRows)
private def box27686_22_gram1603_left : Option (Grid 12) := box27686_22_gram1603_leftRows.map Grid.ofRows
private theorem box27686_22_gram1603_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1603_run0 0 0 1 10 (127918485426350) false = box27686_22_gram1603_left := by decide +kernel

private def box27686_22_gram1603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1603_run0 0 0 1 10 (127918485426350) true).map Grid.toRows)
private def box27686_22_gram1603_right : Option (Grid 12) := box27686_22_gram1603_rightRows.map Grid.ofRows
private theorem box27686_22_gram1603_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1603_run0 0 0 1 10 (127918485426350) true = box27686_22_gram1603_right := by decide +kernel

private def box27686_22_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1603_left.bind (run row27686Orientation.signs 15 0x984084a75273807387a132707051503150735371403187a375a1a471a371))).map Grid.toRows)
private def box27686_22_gram1604_run0 : Option (Grid 12) := box27686_22_gram1604_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1604_run0_eq : (box27686_22_gram1603_left.bind (run row27686Orientation.signs 15 0x984084a75273807387a132707051503150735371403187a375a1a471a371)) = box27686_22_gram1604_run0 := by decide +kernel

private theorem box27686_22_gram1604_run : box27686_22_gram1603_left.bind (run row27686Orientation.signs 15 0x984084a75273807387a132707051503150735371403187a375a1a471a371) = box27686_22_gram1604_run0 :=
  box27686_22_gram1604_run0_eq

private def box27686_22_gram1604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1604_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1604_left : Option (Grid 12) := box27686_22_gram1604_leftRows.map Grid.ofRows
private theorem box27686_22_gram1604_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1604_run0 0 0 3 7 (59900810191492) false = box27686_22_gram1604_left := by decide +kernel

private def box27686_22_gram1604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1604_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1604_right : Option (Grid 12) := box27686_22_gram1604_rightRows.map Grid.ofRows
private theorem box27686_22_gram1604_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1604_run0 0 0 3 7 (59900810191492) true = box27686_22_gram1604_right := by decide +kernel

private def box27686_22_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1604_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671973186217621984096b861a5978382738173217380737653984391438471a6218621327084a743a761a587a382a38493a273827381732173a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1605_run0 : Option (Grid 12) := box27686_22_gram1605_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1605_run0_eq : (box27686_22_gram1604_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671973186217621984096b861a5978382738173217380737653984391438471a6218621327084a743a761a587a382a38493a273827381732173a6536352a3715371437170313270)) = box27686_22_gram1605_run0 := by decide +kernel

private def box27686_22_gram1605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1605_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b663759671973186217621))).map Grid.toRows)
private def box27686_22_gram1605_run32 : Option (Grid 12) := box27686_22_gram1605_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1605_run32_eq : (box27686_22_gram1605_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b663759671973186217621)) = box27686_22_gram1605_run32 := by decide +kernel

private theorem box27686_22_gram1605_run : box27686_22_gram1604_left.bind (run row27686Orientation.signs 41 0x63b996b8b39898b663759671973186217621984096b861a5978382738173217380737653984391438471a6218621327084a743a761a587a382a38493a273827381732173a6536352a3715371437170313270) = box27686_22_gram1605_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b663759671973186217621984096b861a5978382738173217380737653984391438471a6218621327084a743a761a587a382a38493a273827381732173a6536352a3715371437170313270 box27686_22_gram1605_run0_eq (box27686_22_gram1605_run32_eq)

def box27686_22_gram1605 : Tree 12 := .close 41 0x63b996b8b39898b663759671973186217621984096b861a5978382738173217380737653984391438471a6218621327084a743a761a587a382a38493a273827381732173a6536352a3715371437170313270
private theorem box27686_22_gram1605_checked : box27686_22_gram1605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1604_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1605_run (by decide +kernel)

private def box27686_22_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1604_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a39671973186217621a94096b861a598a381939783827398439143904376a284714031a621862184a03270a94043a761a587a382a38493a983a273827381732173a073a6536352a371537170313270))).map Grid.toRows)
private def box27686_22_gram1606_run0 : Option (Grid 12) := box27686_22_gram1606_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1606_run0_eq : (box27686_22_gram1604_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a39671973186217621a94096b861a598a381939783827398439143904376a284714031a621862184a03270a94043a761a587a382a38493a983a273827381732173a073a6536352a371537170313270)) = box27686_22_gram1606_run0 := by decide +kernel

private def box27686_22_gram1606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1606_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6637598a39671973186217621a94096b861a5))).map Grid.toRows)
private def box27686_22_gram1606_run32 : Option (Grid 12) := box27686_22_gram1606_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1606_run32_eq : (box27686_22_gram1606_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6637598a39671973186217621a94096b861a5)) = box27686_22_gram1606_run32 := by decide +kernel

private theorem box27686_22_gram1606_run : box27686_22_gram1604_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b6637598a39671973186217621a94096b861a598a381939783827398439143904376a284714031a621862184a03270a94043a761a587a382a38493a983a273827381732173a073a6536352a371537170313270) = box27686_22_gram1606_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b6637598a39671973186217621a94096b861a598a381939783827398439143904376a284714031a621862184a03270a94043a761a587a382a38493a983a273827381732173a073a6536352a371537170313270 box27686_22_gram1606_run0_eq (box27686_22_gram1606_run32_eq)

def box27686_22_gram1606 : Tree 12 := .close 45 0x63b996b8b39898b6637598a39671973186217621a94096b861a598a381939783827398439143904376a284714031a621862184a03270a94043a761a587a382a38493a983a273827381732173a073a6536352a371537170313270
private theorem box27686_22_gram1606_checked : box27686_22_gram1606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1604_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1606_run (by decide +kernel)

def box27686_22_gram1604 : Tree 12 := .split 15 0x984084a75273807387a132707051503150735371403187a375a1a471a371 3 7 (59900810191492) box27686_22_gram1605 box27686_22_gram1606
private theorem box27686_22_gram1604_checked : box27686_22_gram1604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1603_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1604_run box27686_22_gram1604_left_eq box27686_22_gram1604_right_eq box27686_22_gram1605_checked box27686_22_gram1606_checked

private def box27686_22_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1603_right.bind (run row27686Orientation.signs 32 0x617576216175762161a576a2a62161a582a1a62161a58493a2732173a6213270984061a521738073a653635270515031327052739143904353717051403184a743a787a3a273507387a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram1607_run0 : Option (Grid 12) := box27686_22_gram1607_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1607_run0_eq : (box27686_22_gram1603_right.bind (run row27686Orientation.signs 32 0x617576216175762161a576a2a62161a582a1a62161a58493a2732173a6213270984061a521738073a653635270515031327052739143904353717051403184a743a787a3a273507387a175a1a471a371)) = box27686_22_gram1607_run0 := by decide +kernel

private def box27686_22_gram1607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1607_run0.bind (run row27686Orientation.signs 8 0x617576216175762161a576a2a62161a5))).map Grid.toRows)
private def box27686_22_gram1607_run32 : Option (Grid 12) := box27686_22_gram1607_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1607_run32_eq : (box27686_22_gram1607_run0.bind (run row27686Orientation.signs 8 0x617576216175762161a576a2a62161a5)) = box27686_22_gram1607_run32 := by decide +kernel

private theorem box27686_22_gram1607_run : box27686_22_gram1603_right.bind (run row27686Orientation.signs 40 0x617576216175762161a576a2a62161a582a1a62161a58493a2732173a6213270984061a521738073a653635270515031327052739143904353717051403184a743a787a3a273507387a175a1a471a371) = box27686_22_gram1607_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x617576216175762161a576a2a62161a582a1a62161a58493a2732173a6213270984061a521738073a653635270515031327052739143904353717051403184a743a787a3a273507387a175a1a471a371 box27686_22_gram1607_run0_eq (box27686_22_gram1607_run32_eq)

private def box27686_22_gram1607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1607_run32 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1607_left : Option (Grid 12) := box27686_22_gram1607_leftRows.map Grid.ofRows
private theorem box27686_22_gram1607_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1607_run32 0 0 3 7 (59900810191492) false = box27686_22_gram1607_left := by decide +kernel

private def box27686_22_gram1607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1607_run32 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1607_right : Option (Grid 12) := box27686_22_gram1607_rightRows.map Grid.ofRows
private theorem box27686_22_gram1607_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1607_run32 0 0 3 7 (59900810191492) true = box27686_22_gram1607_right := by decide +kernel

private def box27686_22_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1607_left.bind (run row27686Orientation.signs 32 0x816281328261327086b996b898b66175967170519731503186217621984086b984a7617587a382a3a2738273817321738073914390439671a37153714371973176213270))).map Grid.toRows)
private def box27686_22_gram1608_run0 : Option (Grid 12) := box27686_22_gram1608_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1608_run0_eq : (box27686_22_gram1607_left.bind (run row27686Orientation.signs 32 0x816281328261327086b996b898b66175967170519731503186217621984086b984a7617587a382a3a2738273817321738073914390439671a37153714371973176213270)) = box27686_22_gram1608_run0 := by decide +kernel

private def box27686_22_gram1608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1608_run0.bind (run row27686Orientation.signs 2 0x81628132))).map Grid.toRows)
private def box27686_22_gram1608_run32 : Option (Grid 12) := box27686_22_gram1608_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1608_run32_eq : (box27686_22_gram1608_run0.bind (run row27686Orientation.signs 2 0x81628132)) = box27686_22_gram1608_run32 := by decide +kernel

private theorem box27686_22_gram1608_run : box27686_22_gram1607_left.bind (run row27686Orientation.signs 34 0x816281328261327086b996b898b66175967170519731503186217621984086b984a7617587a382a3a2738273817321738073914390439671a37153714371973176213270) = box27686_22_gram1608_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x816281328261327086b996b898b66175967170519731503186217621984086b984a7617587a382a3a2738273817321738073914390439671a37153714371973176213270 box27686_22_gram1608_run0_eq (box27686_22_gram1608_run32_eq)

def box27686_22_gram1608 : Tree 12 := .close 34 0x816281328261327086b996b898b66175967170519731503186217621984086b984a7617587a382a3a2738273817321738073914390439671a37153714371973176213270
private theorem box27686_22_gram1608_checked : box27686_22_gram1608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1607_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1608_run (by decide +kernel)

private def box27686_22_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1607_right.bind (run row27686Orientation.signs 30 0x81628132826186b996b898b66175827381739671862176213270984086b984a7617587a382a3a27382738173217380739671a3719731703176213270))).map Grid.toRows)
private def box27686_22_gram1609_run0 : Option (Grid 12) := box27686_22_gram1609_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1609_run0_eq : (box27686_22_gram1607_right.bind (run row27686Orientation.signs 30 0x81628132826186b996b898b66175827381739671862176213270984086b984a7617587a382a3a27382738173217380739671a3719731703176213270)) = box27686_22_gram1609_run0 := by decide +kernel

private theorem box27686_22_gram1609_run : box27686_22_gram1607_right.bind (run row27686Orientation.signs 30 0x81628132826186b996b898b66175827381739671862176213270984086b984a7617587a382a3a27382738173217380739671a3719731703176213270) = box27686_22_gram1609_run0 :=
  box27686_22_gram1609_run0_eq

def box27686_22_gram1609 : Tree 12 := .close 30 0x81628132826186b996b898b66175827381739671862176213270984086b984a7617587a382a3a27382738173217380739671a3719731703176213270
private theorem box27686_22_gram1609_checked : box27686_22_gram1609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1607_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1609_run (by decide +kernel)

def box27686_22_gram1607 : Tree 12 := .split 40 0x617576216175762161a576a2a62161a582a1a62161a58493a2732173a6213270984061a521738073a653635270515031327052739143904353717051403184a743a787a3a273507387a175a1a471a371 3 7 (59900810191492) box27686_22_gram1608 box27686_22_gram1609
private theorem box27686_22_gram1607_checked : box27686_22_gram1607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1603_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1607_run box27686_22_gram1607_left_eq box27686_22_gram1607_right_eq box27686_22_gram1608_checked box27686_22_gram1609_checked

def box27686_22_gram1603 : Tree 12 := .split 7 0x637250315371327075a143717031 1 10 (127918485426350) box27686_22_gram1604 box27686_22_gram1607
private theorem box27686_22_gram1603_checked : box27686_22_gram1603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1595_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1603_run box27686_22_gram1603_left_eq box27686_22_gram1603_right_eq box27686_22_gram1604_checked box27686_22_gram1607_checked

def box27686_22_gram1595 : Tree 12 := .split 0 0x0 1 7 (-59722300216938) box27686_22_gram1596 box27686_22_gram1603
theorem box27686_22_gram1595_checked : box27686_22_gram1595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1581_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1595_run box27686_22_gram1595_left_eq box27686_22_gram1595_right_eq box27686_22_gram1596_checked box27686_22_gram1603_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
