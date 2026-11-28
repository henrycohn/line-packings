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
private def box27686_31_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1602_right.bind (run row27686Orientation.signs 5 0x92304031327043717031))).map Grid.toRows)
private def box27686_31_gram1616_run0 : Option (Grid 12) := box27686_31_gram1616_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1616_run0_eq : (box27686_31_gram1602_right.bind (run row27686Orientation.signs 5 0x92304031327043717031)) = box27686_31_gram1616_run0 := by decide +kernel

private theorem box27686_31_gram1616_run : box27686_31_gram1602_right.bind (run row27686Orientation.signs 5 0x92304031327043717031) = box27686_31_gram1616_run0 :=
  box27686_31_gram1616_run0_eq

private def box27686_31_gram1616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1616_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram1616_left : Option (Grid 12) := box27686_31_gram1616_leftRows.map Grid.ofRows
private theorem box27686_31_gram1616_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1616_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1616_left := by decide +kernel

private def box27686_31_gram1616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1616_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram1616_right : Option (Grid 12) := box27686_31_gram1616_rightRows.map Grid.ofRows
private theorem box27686_31_gram1616_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1616_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1616_right := by decide +kernel

private def box27686_31_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1616_left.bind (run row27686Orientation.signs 5 0x9830807387a187a3a371))).map Grid.toRows)
private def box27686_31_gram1617_run0 : Option (Grid 12) := box27686_31_gram1617_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1617_run0_eq : (box27686_31_gram1616_left.bind (run row27686Orientation.signs 5 0x9830807387a187a3a371)) = box27686_31_gram1617_run0 := by decide +kernel

private theorem box27686_31_gram1617_run : box27686_31_gram1616_left.bind (run row27686Orientation.signs 5 0x9830807387a187a3a371) = box27686_31_gram1617_run0 :=
  box27686_31_gram1617_run0_eq

private def box27686_31_gram1617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1617_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram1617_left : Option (Grid 12) := box27686_31_gram1617_leftRows.map Grid.ofRows
private theorem box27686_31_gram1617_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1617_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram1617_left := by decide +kernel

private def box27686_31_gram1617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1617_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram1617_right : Option (Grid 12) := box27686_31_gram1617_rightRows.map Grid.ofRows
private theorem box27686_31_gram1617_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1617_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram1617_right := by decide +kernel

private def box27686_31_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1617_left.bind (run row27686Orientation.signs 32 0x7193978387a1879197319174819397839873917387a187419731917481939783917387a187419840917481939783917387a184a18493819397839843847184a0984084a78493a0738073914387a1a47143717031))).map Grid.toRows)
private def box27686_31_gram1618_run0 : Option (Grid 12) := box27686_31_gram1618_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1618_run0_eq : (box27686_31_gram1617_left.bind (run row27686Orientation.signs 32 0x7193978387a1879197319174819397839873917387a187419731917481939783917387a187419840917481939783917387a184a18493819397839843847184a0984084a78493a0738073914387a1a47143717031)) = box27686_31_gram1618_run0 := by decide +kernel

private def box27686_31_gram1618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1618_run0.bind (run row27686Orientation.signs 10 0x7193978387a18791973191748193978398739173))).map Grid.toRows)
private def box27686_31_gram1618_run32 : Option (Grid 12) := box27686_31_gram1618_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1618_run32_eq : (box27686_31_gram1618_run0.bind (run row27686Orientation.signs 10 0x7193978387a18791973191748193978398739173)) = box27686_31_gram1618_run32 := by decide +kernel

private theorem box27686_31_gram1618_run : box27686_31_gram1617_left.bind (run row27686Orientation.signs 42 0x7193978387a1879197319174819397839873917387a187419731917481939783917387a187419840917481939783917387a184a18493819397839843847184a0984084a78493a0738073914387a1a47143717031) = box27686_31_gram1618_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x7193978387a1879197319174819397839873917387a187419731917481939783917387a187419840917481939783917387a184a18493819397839843847184a0984084a78493a0738073914387a1a47143717031 box27686_31_gram1618_run0_eq (box27686_31_gram1618_run32_eq)

def box27686_31_gram1618 : Tree 12 := .close 42 0x7193978387a1879197319174819397839873917387a187419731917481939783917387a187419840917481939783917387a184a18493819397839843847184a0984084a78493a0738073914387a1a47143717031
private theorem box27686_31_gram1618_checked : box27686_31_gram1618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1617_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1618_run (by decide +kernel)

private def box27686_31_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1617_right.bind (run row27686Orientation.signs 32 0xb39881939173984091749783807387a18193917384719174978387a1819391739174978387a181939173984091749783807387a18193984384a1819376536372534184a09840765354715371403184a032708493a0738073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram1619_run0 : Option (Grid 12) := box27686_31_gram1619_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1619_run0_eq : (box27686_31_gram1617_right.bind (run row27686Orientation.signs 32 0xb39881939173984091749783807387a18193917384719174978387a1819391739174978387a181939173984091749783807387a18193984384a1819376536372534184a09840765354715371403184a032708493a0738073914375a1a471a37143717031)) = box27686_31_gram1619_run0 := by decide +kernel

private def box27686_31_gram1619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1619_run0.bind (run row27686Orientation.signs 18 0xb39881939173984091749783807387a18193917384719174978387a18193917391749783))).map Grid.toRows)
private def box27686_31_gram1619_run32 : Option (Grid 12) := box27686_31_gram1619_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1619_run32_eq : (box27686_31_gram1619_run0.bind (run row27686Orientation.signs 18 0xb39881939173984091749783807387a18193917384719174978387a18193917391749783)) = box27686_31_gram1619_run32 := by decide +kernel

private theorem box27686_31_gram1619_run : box27686_31_gram1617_right.bind (run row27686Orientation.signs 50 0xb39881939173984091749783807387a18193917384719174978387a1819391739174978387a181939173984091749783807387a18193984384a1819376536372534184a09840765354715371403184a032708493a0738073914375a1a471a37143717031) = box27686_31_gram1619_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb39881939173984091749783807387a18193917384719174978387a1819391739174978387a181939173984091749783807387a18193984384a1819376536372534184a09840765354715371403184a032708493a0738073914375a1a471a37143717031 box27686_31_gram1619_run0_eq (box27686_31_gram1619_run32_eq)

private def box27686_31_gram1619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1619_run32 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram1619_left : Option (Grid 12) := box27686_31_gram1619_leftRows.map Grid.ofRows
private theorem box27686_31_gram1619_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1619_run32 0 0 3 7 (63243988010995) false = box27686_31_gram1619_left := by decide +kernel

private def box27686_31_gram1619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1619_run32 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram1619_right : Option (Grid 12) := box27686_31_gram1619_rightRows.map Grid.ofRows
private theorem box27686_31_gram1619_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1619_run32 0 0 3 7 (63243988010995) true = box27686_31_gram1619_right := by decide +kernel

private def box27686_31_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1619_left.bind (run row27686Orientation.signs 32 0x826186b996b86197617576329671973186217621984063b996b8b39861a59174978382738073a6537653635287a190318621984061a5819382735273917321738073a6536352847140313270917484939783527387a1a37153714371903170313270))).map Grid.toRows)
private def box27686_31_gram1620_run0 : Option (Grid 12) := box27686_31_gram1620_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1620_run0_eq : (box27686_31_gram1619_left.bind (run row27686Orientation.signs 32 0x826186b996b86197617576329671973186217621984063b996b8b39861a59174978382738073a6537653635287a190318621984061a5819382735273917321738073a6536352847140313270917484939783527387a1a37153714371903170313270)) = box27686_31_gram1620_run0 := by decide +kernel

private def box27686_31_gram1620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1620_run0.bind (run row27686Orientation.signs 17 0x826186b996b86197617576329671973186217621984063b996b8b39861a591749783))).map Grid.toRows)
private def box27686_31_gram1620_run32 : Option (Grid 12) := box27686_31_gram1620_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1620_run32_eq : (box27686_31_gram1620_run0.bind (run row27686Orientation.signs 17 0x826186b996b86197617576329671973186217621984063b996b8b39861a591749783)) = box27686_31_gram1620_run32 := by decide +kernel

private theorem box27686_31_gram1620_run : box27686_31_gram1619_left.bind (run row27686Orientation.signs 49 0x826186b996b86197617576329671973186217621984063b996b8b39861a59174978382738073a6537653635287a190318621984061a5819382735273917321738073a6536352847140313270917484939783527387a1a37153714371903170313270) = box27686_31_gram1620_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x826186b996b86197617576329671973186217621984063b996b8b39861a59174978382738073a6537653635287a190318621984061a5819382735273917321738073a6536352847140313270917484939783527387a1a37153714371903170313270 box27686_31_gram1620_run0_eq (box27686_31_gram1620_run32_eq)

def box27686_31_gram1620 : Tree 12 := .close 49 0x826186b996b86197617576329671973186217621984063b996b8b39861a59174978382738073a6537653635287a190318621984061a5819382735273917321738073a6536352847140313270917484939783527387a1a37153714371903170313270
private theorem box27686_31_gram1620_checked : box27686_31_gram1620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1619_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1620_run (by decide +kernel)

private def box27686_31_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1619_right.bind (run row27686Orientation.signs 32 0x21b8b197b175b2658273b753b562b16287a1b781b281b398b198b597b29761a5b18491748193978382739173a653635287a1b78195718471973192a0a9409840b198b197917481939783a273527391732173807387a1b7818471534197319031403132709840b1849174b79384938193a9839783b1839173a0738073637287a1a37143717031))).map Grid.toRows)
private def box27686_31_gram1621_run0 : Option (Grid 12) := box27686_31_gram1621_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1621_run0_eq : (box27686_31_gram1619_right.bind (run row27686Orientation.signs 32 0x21b8b197b175b2658273b753b562b16287a1b781b281b398b198b597b29761a5b18491748193978382739173a653635287a1b78195718471973192a0a9409840b198b197917481939783a273527391732173807387a1b7818471534197319031403132709840b1849174b79384938193a9839783b1839173a0738073637287a1a37143717031)) = box27686_31_gram1621_run0 := by decide +kernel

private def box27686_31_gram1621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1621_run0.bind (run row27686Orientation.signs 32 0x21b8b197b175b2658273b753b562b16287a1b781b281b398b198b597b29761a5b18491748193978382739173a653635287a1b78195718471973192a0a9409840b198b1979174))).map Grid.toRows)
private def box27686_31_gram1621_run32 : Option (Grid 12) := box27686_31_gram1621_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1621_run32_eq : (box27686_31_gram1621_run0.bind (run row27686Orientation.signs 32 0x21b8b197b175b2658273b753b562b16287a1b781b281b398b198b597b29761a5b18491748193978382739173a653635287a1b78195718471973192a0a9409840b198b1979174)) = box27686_31_gram1621_run32 := by decide +kernel

private def box27686_31_gram1621_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1621_run32.bind (run row27686Orientation.signs 3 0x21b8b197b175))).map Grid.toRows)
private def box27686_31_gram1621_run64 : Option (Grid 12) := box27686_31_gram1621_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1621_run64_eq : (box27686_31_gram1621_run32.bind (run row27686Orientation.signs 3 0x21b8b197b175)) = box27686_31_gram1621_run64 := by decide +kernel

private theorem box27686_31_gram1621_run : box27686_31_gram1619_right.bind (run row27686Orientation.signs 67 0x21b8b197b175b2658273b753b562b16287a1b781b281b398b198b597b29761a5b18491748193978382739173a653635287a1b78195718471973192a0a9409840b198b197917481939783a273527391732173807387a1b7818471534197319031403132709840b1849174b79384938193a9839783b1839173a0738073637287a1a37143717031) = box27686_31_gram1621_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x21b8b197b175b2658273b753b562b16287a1b781b281b398b198b597b29761a5b18491748193978382739173a653635287a1b78195718471973192a0a9409840b198b197917481939783a273527391732173807387a1b7818471534197319031403132709840b1849174b79384938193a9839783b1839173a0738073637287a1a37143717031 box27686_31_gram1621_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x21b8b197b175b2658273b753b562b16287a1b781b281b398b198b597b29761a5b18491748193978382739173a653635287a1b78195718471973192a0a9409840b198b1979174 box27686_31_gram1621_run32_eq (box27686_31_gram1621_run64_eq))

def box27686_31_gram1621 : Tree 12 := .close 67 0x21b8b197b175b2658273b753b562b16287a1b781b281b398b198b597b29761a5b18491748193978382739173a653635287a1b78195718471973192a0a9409840b198b197917481939783a273527391732173807387a1b7818471534197319031403132709840b1849174b79384938193a9839783b1839173a0738073637287a1a37143717031
private theorem box27686_31_gram1621_checked : box27686_31_gram1621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1619_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1621_run (by decide +kernel)

def box27686_31_gram1619 : Tree 12 := .split 50 0xb39881939173984091749783807387a18193917384719174978387a1819391739174978387a181939173984091749783807387a18193984384a1819376536372534184a09840765354715371403184a032708493a0738073914375a1a471a37143717031 3 7 (63243988010995) box27686_31_gram1620 box27686_31_gram1621
private theorem box27686_31_gram1619_checked : box27686_31_gram1619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1617_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1619_run box27686_31_gram1619_left_eq box27686_31_gram1619_right_eq box27686_31_gram1620_checked box27686_31_gram1621_checked

def box27686_31_gram1617 : Tree 12 := .split 5 0x9830807387a187a3a371 1 7 (-63048999460579) box27686_31_gram1618 box27686_31_gram1619
private theorem box27686_31_gram1617_checked : box27686_31_gram1617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1616_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1617_run box27686_31_gram1617_left_eq box27686_31_gram1617_right_eq box27686_31_gram1618_checked box27686_31_gram1619_checked

private def box27686_31_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1616_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_31_gram1622_run0 : Option (Grid 12) := box27686_31_gram1622_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1622_run0_eq : (box27686_31_gram1616_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_31_gram1622_run0 := by decide +kernel

private theorem box27686_31_gram1622_run : box27686_31_gram1616_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_31_gram1622_run0 :=
  box27686_31_gram1622_run0_eq

private def box27686_31_gram1622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1622_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram1622_left : Option (Grid 12) := box27686_31_gram1622_leftRows.map Grid.ofRows
private theorem box27686_31_gram1622_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1622_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram1622_left := by decide +kernel

private def box27686_31_gram1622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1622_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram1622_right : Option (Grid 12) := box27686_31_gram1622_rightRows.map Grid.ofRows
private theorem box27686_31_gram1622_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1622_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram1622_right := by decide +kernel

private def box27686_31_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1622_left.bind (run row27686Orientation.signs 32 0xb398819391749783807387a184a198408193917384719031984091749783807387a181939173b7949174978387a1819391739174978387a1819398408493847184a098408073403184a787a3a073914375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_31_gram1623_run0 : Option (Grid 12) := box27686_31_gram1623_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1623_run0_eq : (box27686_31_gram1622_left.bind (run row27686Orientation.signs 32 0xb398819391749783807387a184a198408193917384719031984091749783807387a181939173b7949174978387a1819391739174978387a1819398408493847184a098408073403184a787a3a073914375a1a4718471a37143717031)) = box27686_31_gram1623_run0 := by decide +kernel

private def box27686_31_gram1623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1623_run0.bind (run row27686Orientation.signs 14 0xb398819391749783807387a184a19840819391738471903198409174))).map Grid.toRows)
private def box27686_31_gram1623_run32 : Option (Grid 12) := box27686_31_gram1623_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1623_run32_eq : (box27686_31_gram1623_run0.bind (run row27686Orientation.signs 14 0xb398819391749783807387a184a19840819391738471903198409174)) = box27686_31_gram1623_run32 := by decide +kernel

private theorem box27686_31_gram1623_run : box27686_31_gram1622_left.bind (run row27686Orientation.signs 46 0xb398819391749783807387a184a198408193917384719031984091749783807387a181939173b7949174978387a1819391739174978387a1819398408493847184a098408073403184a787a3a073914375a1a4718471a37143717031) = box27686_31_gram1623_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb398819391749783807387a184a198408193917384719031984091749783807387a181939173b7949174978387a1819391739174978387a1819398408493847184a098408073403184a787a3a073914375a1a4718471a37143717031 box27686_31_gram1623_run0_eq (box27686_31_gram1623_run32_eq)

private def box27686_31_gram1623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1623_run32 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram1623_left : Option (Grid 12) := box27686_31_gram1623_leftRows.map Grid.ofRows
private theorem box27686_31_gram1623_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1623_run32 0 0 3 7 (63243988010995) false = box27686_31_gram1623_left := by decide +kernel

private def box27686_31_gram1623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1623_run32 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram1623_right : Option (Grid 12) := box27686_31_gram1623_rightRows.map Grid.ofRows
private theorem box27686_31_gram1623_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1623_run32 0 0 3 7 (63243988010995) true = box27686_31_gram1623_right := by decide +kernel

private def box27686_31_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1623_left.bind (run row27686Orientation.signs 30 0x52b6b281b598b198b597b184819398738273527391732173b781957185718471874197313270b198b1849174849381939783b183917387a170319840))).map Grid.toRows)
private def box27686_31_gram1624_run0 : Option (Grid 12) := box27686_31_gram1624_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1624_run0_eq : (box27686_31_gram1623_left.bind (run row27686Orientation.signs 30 0x52b6b281b598b198b597b184819398738273527391732173b781957185718471874197313270b198b1849174849381939783b183917387a170319840)) = box27686_31_gram1624_run0 := by decide +kernel

private theorem box27686_31_gram1624_run : box27686_31_gram1623_left.bind (run row27686Orientation.signs 30 0x52b6b281b598b198b597b184819398738273527391732173b781957185718471874197313270b198b1849174849381939783b183917387a170319840) = box27686_31_gram1624_run0 :=
  box27686_31_gram1624_run0_eq

def box27686_31_gram1624 : Tree 12 := .close 30 0x52b6b281b598b198b597b184819398738273527391732173b781957185718471874197313270b198b1849174849381939783b183917387a170319840
private theorem box27686_31_gram1624_checked : box27686_31_gram1624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1623_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1624_run (by decide +kernel)

private def box27686_31_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1623_right.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b571957197318731b398b198b1849174819397839873827352739173217387a1b7818471874197313270b1989174849381939783b1839873917387a153714371874197317031))).map Grid.toRows)
private def box27686_31_gram1625_run0 : Option (Grid 12) := box27686_31_gram1625_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1625_run0_eq : (box27686_31_gram1623_right.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b571957197318731b398b198b1849174819397839873827352739173217387a1b7818471874197313270b1989174849381939783b1839873917387a153714371874197317031)) = box27686_31_gram1625_run0 := by decide +kernel

private def box27686_31_gram1625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1625_run0.bind (run row27686Orientation.signs 11 0x97b5b7959783b753b56287a1b781b281b57195719731))).map Grid.toRows)
private def box27686_31_gram1625_run32 : Option (Grid 12) := box27686_31_gram1625_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1625_run32_eq : (box27686_31_gram1625_run0.bind (run row27686Orientation.signs 11 0x97b5b7959783b753b56287a1b781b281b57195719731)) = box27686_31_gram1625_run32 := by decide +kernel

private theorem box27686_31_gram1625_run : box27686_31_gram1623_right.bind (run row27686Orientation.signs 43 0x97b5b7959783b753b56287a1b781b281b571957197318731b398b198b1849174819397839873827352739173217387a1b7818471874197313270b1989174849381939783b1839873917387a153714371874197317031) = box27686_31_gram1625_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x97b5b7959783b753b56287a1b781b281b571957197318731b398b198b1849174819397839873827352739173217387a1b7818471874197313270b1989174849381939783b1839873917387a153714371874197317031 box27686_31_gram1625_run0_eq (box27686_31_gram1625_run32_eq)

def box27686_31_gram1625 : Tree 12 := .close 43 0x97b5b7959783b753b56287a1b781b281b571957197318731b398b198b1849174819397839873827352739173217387a1b7818471874197313270b1989174849381939783b1839873917387a153714371874197317031
private theorem box27686_31_gram1625_checked : box27686_31_gram1625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1623_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1625_run (by decide +kernel)

def box27686_31_gram1623 : Tree 12 := .split 46 0xb398819391749783807387a184a198408193917384719031984091749783807387a181939173b7949174978387a1819391739174978387a1819398408493847184a098408073403184a787a3a073914375a1a4718471a37143717031 3 7 (63243988010995) box27686_31_gram1624 box27686_31_gram1625
private theorem box27686_31_gram1623_checked : box27686_31_gram1623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1622_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1623_run box27686_31_gram1623_left_eq box27686_31_gram1623_right_eq box27686_31_gram1624_checked box27686_31_gram1625_checked

private def box27686_31_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1622_right.bind (run row27686Orientation.signs 12 0x84a7807353415471403187a375a1a471a371637143717031))).map Grid.toRows)
private def box27686_31_gram1626_run0 : Option (Grid 12) := box27686_31_gram1626_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1626_run0_eq : (box27686_31_gram1622_right.bind (run row27686Orientation.signs 12 0x84a7807353415471403187a375a1a471a371637143717031)) = box27686_31_gram1626_run0 := by decide +kernel

private theorem box27686_31_gram1626_run : box27686_31_gram1622_right.bind (run row27686Orientation.signs 12 0x84a7807353415471403187a375a1a471a371637143717031) = box27686_31_gram1626_run0 :=
  box27686_31_gram1626_run0_eq

private def box27686_31_gram1626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1626_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram1626_left : Option (Grid 12) := box27686_31_gram1626_leftRows.map Grid.ofRows
private theorem box27686_31_gram1626_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1626_run0 0 0 3 7 (63243988010995) false = box27686_31_gram1626_left := by decide +kernel

private def box27686_31_gram1626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1626_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram1626_right : Option (Grid 12) := box27686_31_gram1626_rightRows.map Grid.ofRows
private theorem box27686_31_gram1626_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1626_run0 0 0 3 7 (63243988010995) true = box27686_31_gram1626_right := by decide +kernel

private def box27686_31_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1626_left.bind (run row27686Orientation.signs 27 0x8193765363529840527321738073904384719731403184a0327087a384938173a07380739143637287a1a37153714371703132709840))).map Grid.toRows)
private def box27686_31_gram1627_run0 : Option (Grid 12) := box27686_31_gram1627_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1627_run0_eq : (box27686_31_gram1626_left.bind (run row27686Orientation.signs 27 0x8193765363529840527321738073904384719731403184a0327087a384938173a07380739143637287a1a37153714371703132709840)) = box27686_31_gram1627_run0 := by decide +kernel

private theorem box27686_31_gram1627_run : box27686_31_gram1626_left.bind (run row27686Orientation.signs 27 0x8193765363529840527321738073904384719731403184a0327087a384938173a07380739143637287a1a37153714371703132709840) = box27686_31_gram1627_run0 :=
  box27686_31_gram1627_run0_eq

private def box27686_31_gram1627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1627_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram1627_left : Option (Grid 12) := box27686_31_gram1627_leftRows.map Grid.ofRows
private theorem box27686_31_gram1627_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1627_run0 0 0 1 10 (114460207341168) false = box27686_31_gram1627_left := by decide +kernel

private def box27686_31_gram1627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1627_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram1627_right : Option (Grid 12) := box27686_31_gram1627_rightRows.map Grid.ofRows
private theorem box27686_31_gram1627_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1627_run0 0 0 1 10 (114460207341168) true = box27686_31_gram1627_right := by decide +kernel

private def box27686_31_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1627_left.bind (run row27686Orientation.signs 32 0x60a996b890a8a09898b6a68585738073605287a19671a05150318621762186b996b8617598a396a38193527391735073a6536352537186217621a94061a5a675a983978382735273a073a65387a185a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram1628_run0 : Option (Grid 12) := box27686_31_gram1628_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1628_run0_eq : (box27686_31_gram1627_left.bind (run row27686Orientation.signs 32 0x60a996b890a8a09898b6a68585738073605287a19671a05150318621762186b996b8617598a396a38193527391735073a6536352537186217621a94061a5a675a983978382735273a073a65387a185a175a1a471a371)) = box27686_31_gram1628_run0 := by decide +kernel

private def box27686_31_gram1628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1628_run0.bind (run row27686Orientation.signs 11 0x60a996b890a8a09898b6a68585738073605287a19671))).map Grid.toRows)
private def box27686_31_gram1628_run32 : Option (Grid 12) := box27686_31_gram1628_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1628_run32_eq : (box27686_31_gram1628_run0.bind (run row27686Orientation.signs 11 0x60a996b890a8a09898b6a68585738073605287a19671)) = box27686_31_gram1628_run32 := by decide +kernel

private theorem box27686_31_gram1628_run : box27686_31_gram1627_left.bind (run row27686Orientation.signs 43 0x60a996b890a8a09898b6a68585738073605287a19671a05150318621762186b996b8617598a396a38193527391735073a6536352537186217621a94061a5a675a983978382735273a073a65387a185a175a1a471a371) = box27686_31_gram1628_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x60a996b890a8a09898b6a68585738073605287a19671a05150318621762186b996b8617598a396a38193527391735073a6536352537186217621a94061a5a675a983978382735273a073a65387a185a175a1a471a371 box27686_31_gram1628_run0_eq (box27686_31_gram1628_run32_eq)

def box27686_31_gram1628 : Tree 12 := .close 43 0x60a996b890a8a09898b6a68585738073605287a19671a05150318621762186b996b8617598a396a38193527391735073a6536352537186217621a94061a5a675a983978382735273a073a65387a185a175a1a471a371
private theorem box27686_31_gram1628_checked : box27686_31_gram1628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1627_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1628_run (by decide +kernel)

private def box27686_31_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1627_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a3967186217621a94086b996b8617598a396a390436352a62186217621a94043a761a5a6759783a27382735273a073a65387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram1629_run0 : Option (Grid 12) := box27686_31_gram1629_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1629_run0_eq : (box27686_31_gram1627_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a3967186217621a94086b996b8617598a396a390436352a62186217621a94043a761a5a6759783a27382735273a073a65387a175a1a471a371)) = box27686_31_gram1629_run0 := by decide +kernel

private def box27686_31_gram1629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1629_run0.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_31_gram1629_run32 : Option (Grid 12) := box27686_31_gram1629_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1629_run32_eq : (box27686_31_gram1629_run0.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_31_gram1629_run32 := by decide +kernel

private theorem box27686_31_gram1629_run : box27686_31_gram1627_right.bind (run row27686Orientation.signs 33 0x63b996b8b39898b698a3967186217621a94086b996b8617598a396a390436352a62186217621a94043a761a5a6759783a27382735273a073a65387a175a1a471a371) = box27686_31_gram1629_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b698a3967186217621a94086b996b8617598a396a390436352a62186217621a94043a761a5a6759783a27382735273a073a65387a175a1a471a371 box27686_31_gram1629_run0_eq (box27686_31_gram1629_run32_eq)

def box27686_31_gram1629 : Tree 12 := .close 33 0x63b996b8b39898b698a3967186217621a94086b996b8617598a396a390436352a62186217621a94043a761a5a6759783a27382735273a073a65387a175a1a471a371
private theorem box27686_31_gram1629_checked : box27686_31_gram1629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1627_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1629_run (by decide +kernel)

def box27686_31_gram1627 : Tree 12 := .split 27 0x8193765363529840527321738073904384719731403184a0327087a384938173a07380739143637287a1a37153714371703132709840 1 10 (114460207341168) box27686_31_gram1628 box27686_31_gram1629
private theorem box27686_31_gram1627_checked : box27686_31_gram1627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1626_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1627_run box27686_31_gram1627_left_eq box27686_31_gram1627_right_eq box27686_31_gram1628_checked box27686_31_gram1629_checked

private def box27686_31_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1626_right.bind (run row27686Orientation.signs 22 0x819321739843847184a03270984084a787a384938173a07380739143637287a1a37153714371703132709840))).map Grid.toRows)
private def box27686_31_gram1630_run0 : Option (Grid 12) := box27686_31_gram1630_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1630_run0_eq : (box27686_31_gram1626_right.bind (run row27686Orientation.signs 22 0x819321739843847184a03270984084a787a384938173a07380739143637287a1a37153714371703132709840)) = box27686_31_gram1630_run0 := by decide +kernel

private theorem box27686_31_gram1630_run : box27686_31_gram1626_right.bind (run row27686Orientation.signs 22 0x819321739843847184a03270984084a787a384938173a07380739143637287a1a37153714371703132709840) = box27686_31_gram1630_run0 :=
  box27686_31_gram1630_run0_eq

private def box27686_31_gram1630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1630_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram1630_left : Option (Grid 12) := box27686_31_gram1630_leftRows.map Grid.ofRows
private theorem box27686_31_gram1630_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1630_run0 0 0 1 10 (114460207341168) false = box27686_31_gram1630_left := by decide +kernel

private def box27686_31_gram1630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1630_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram1630_right : Option (Grid 12) := box27686_31_gram1630_rightRows.map Grid.ofRows
private theorem box27686_31_gram1630_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1630_run0 0 0 1 10 (114460207341168) true = box27686_31_gram1630_right := by decide +kernel

private def box27686_31_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1630_left.bind (run row27686Orientation.signs 32 0x2186216581936182826186b996b86175917498a39783827387a1967186217621a94061a5819352739173a653765363525371973140319174978382735273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram1631_run0 : Option (Grid 12) := box27686_31_gram1631_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1631_run0_eq : (box27686_31_gram1630_left.bind (run row27686Orientation.signs 32 0x2186216581936182826186b996b86175917498a39783827387a1967186217621a94061a5819352739173a653765363525371973140319174978382735273a07387a175a1a471a371)) = box27686_31_gram1631_run0 := by decide +kernel

private def box27686_31_gram1631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1631_run0.bind (run row27686Orientation.signs 4 0x2186216581936182))).map Grid.toRows)
private def box27686_31_gram1631_run32 : Option (Grid 12) := box27686_31_gram1631_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1631_run32_eq : (box27686_31_gram1631_run0.bind (run row27686Orientation.signs 4 0x2186216581936182)) = box27686_31_gram1631_run32 := by decide +kernel

private theorem box27686_31_gram1631_run : box27686_31_gram1630_left.bind (run row27686Orientation.signs 36 0x2186216581936182826186b996b86175917498a39783827387a1967186217621a94061a5819352739173a653765363525371973140319174978382735273a07387a175a1a471a371) = box27686_31_gram1631_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x2186216581936182826186b996b86175917498a39783827387a1967186217621a94061a5819352739173a653765363525371973140319174978382735273a07387a175a1a471a371 box27686_31_gram1631_run0_eq (box27686_31_gram1631_run32_eq)

def box27686_31_gram1631 : Tree 12 := .close 36 0x2186216581936182826186b996b86175917498a39783827387a1967186217621a94061a5819352739173a653765363525371973140319174978382735273a07387a175a1a471a371
private theorem box27686_31_gram1631_checked : box27686_31_gram1631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1630_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1631_run (by decide +kernel)

private def box27686_31_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1630_right.bind (run row27686Orientation.signs 28 0x98b696718621762186b996b8617598a39671973186217621a94061a5a6537653635253714031a983978382735273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram1632_run0 : Option (Grid 12) := box27686_31_gram1632_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1632_run0_eq : (box27686_31_gram1630_right.bind (run row27686Orientation.signs 28 0x98b696718621762186b996b8617598a39671973186217621a94061a5a6537653635253714031a983978382735273a07387a175a1a471a371)) = box27686_31_gram1632_run0 := by decide +kernel

private theorem box27686_31_gram1632_run : box27686_31_gram1630_right.bind (run row27686Orientation.signs 28 0x98b696718621762186b996b8617598a39671973186217621a94061a5a6537653635253714031a983978382735273a07387a175a1a471a371) = box27686_31_gram1632_run0 :=
  box27686_31_gram1632_run0_eq

def box27686_31_gram1632 : Tree 12 := .close 28 0x98b696718621762186b996b8617598a39671973186217621a94061a5a6537653635253714031a983978382735273a07387a175a1a471a371
private theorem box27686_31_gram1632_checked : box27686_31_gram1632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1630_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1632_run (by decide +kernel)

def box27686_31_gram1630 : Tree 12 := .split 22 0x819321739843847184a03270984084a787a384938173a07380739143637287a1a37153714371703132709840 1 10 (114460207341168) box27686_31_gram1631 box27686_31_gram1632
private theorem box27686_31_gram1630_checked : box27686_31_gram1630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1626_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1630_run box27686_31_gram1630_left_eq box27686_31_gram1630_right_eq box27686_31_gram1631_checked box27686_31_gram1632_checked

def box27686_31_gram1626 : Tree 12 := .split 12 0x84a7807353415471403187a375a1a471a371637143717031 3 7 (63243988010995) box27686_31_gram1627 box27686_31_gram1630
private theorem box27686_31_gram1626_checked : box27686_31_gram1626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1622_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1626_run box27686_31_gram1626_left_eq box27686_31_gram1626_right_eq box27686_31_gram1627_checked box27686_31_gram1630_checked

def box27686_31_gram1622 : Tree 12 := .split 1 0x87a1 1 7 (-63048999460579) box27686_31_gram1623 box27686_31_gram1626
private theorem box27686_31_gram1622_checked : box27686_31_gram1622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1616_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1622_run box27686_31_gram1622_left_eq box27686_31_gram1622_right_eq box27686_31_gram1623_checked box27686_31_gram1626_checked

def box27686_31_gram1616 : Tree 12 := .split 5 0x92304031327043717031 1 10 (108857933793623) box27686_31_gram1617 box27686_31_gram1622
theorem box27686_31_gram1616_checked : box27686_31_gram1616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1602_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1616_run box27686_31_gram1616_left_eq box27686_31_gram1616_right_eq box27686_31_gram1617_checked box27686_31_gram1622_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
