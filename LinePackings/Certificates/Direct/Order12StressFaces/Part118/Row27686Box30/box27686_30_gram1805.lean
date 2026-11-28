module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1787_right.bind (run row27686Orientation.signs 1 0x6372))).map Grid.toRows)
private def box27686_30_gram1805_run0 : Option (Grid 12) := box27686_30_gram1805_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1805_run0_eq : (box27686_30_gram1787_right.bind (run row27686Orientation.signs 1 0x6372)) = box27686_30_gram1805_run0 := by decide +kernel

private theorem box27686_30_gram1805_run : box27686_30_gram1787_right.bind (run row27686Orientation.signs 1 0x6372) = box27686_30_gram1805_run0 :=
  box27686_30_gram1805_run0_eq

private def box27686_30_gram1805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1805_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram1805_left : Option (Grid 12) := box27686_30_gram1805_leftRows.map Grid.ofRows
private theorem box27686_30_gram1805_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1805_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram1805_left := by decide +kernel

private def box27686_30_gram1805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1805_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram1805_right : Option (Grid 12) := box27686_30_gram1805_rightRows.map Grid.ofRows
private theorem box27686_30_gram1805_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1805_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram1805_right := by decide +kernel

private def box27686_30_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1805_left.bind (run row27686Orientation.signs 30 0x87a181939174978387a1819376539174978387a181939174978387a184a1819398409143437140318490984084a743a7807387a175a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram1806_run0 : Option (Grid 12) := box27686_30_gram1806_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1806_run0_eq : (box27686_30_gram1805_left.bind (run row27686Orientation.signs 30 0x87a181939174978387a1819376539174978387a181939174978387a184a1819398409143437140318490984084a743a7807387a175a1a471a3717031)) = box27686_30_gram1806_run0 := by decide +kernel

private theorem box27686_30_gram1806_run : box27686_30_gram1805_left.bind (run row27686Orientation.signs 30 0x87a181939174978387a1819376539174978387a181939174978387a184a1819398409143437140318490984084a743a7807387a175a1a471a3717031) = box27686_30_gram1806_run0 :=
  box27686_30_gram1806_run0_eq

private def box27686_30_gram1806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1806_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram1806_left : Option (Grid 12) := box27686_30_gram1806_leftRows.map Grid.ofRows
private theorem box27686_30_gram1806_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1806_run0 0 0 3 7 (74600751203487) false = box27686_30_gram1806_left := by decide +kernel

private def box27686_30_gram1806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1806_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram1806_right : Option (Grid 12) := box27686_30_gram1806_rightRows.map Grid.ofRows
private theorem box27686_30_gram1806_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1806_run0 0 0 3 7 (74600751203487) true = box27686_30_gram1806_right := by decide +kernel

private def box27686_30_gram1807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1806_left.bind (run row27686Orientation.signs 32 0x63b996b8b3988673763287a1984063b996b8b3988471903186219840819382739173807387a184719031917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a161a59174819397839173a653635287a191748193978352739173217387a14031327091748493819397838573765391436372a37153714371703132709840))).map Grid.toRows)
private def box27686_30_gram1807_run0 : Option (Grid 12) := box27686_30_gram1807_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1807_run0_eq : (box27686_30_gram1806_left.bind (run row27686Orientation.signs 32 0x63b996b8b3988673763287a1984063b996b8b3988471903186219840819382739173807387a184719031917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a161a59174819397839173a653635287a191748193978352739173217387a14031327091748493819397838573765391436372a37153714371703132709840)) = box27686_30_gram1807_run0 := by decide +kernel

private def box27686_30_gram1807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1807_run0.bind (run row27686Orientation.signs 32 0x63b996b8b3988673763287a1984063b996b8b3988471903186219840819382739173807387a184719031917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a19174819397839173))).map Grid.toRows)
private def box27686_30_gram1807_run32 : Option (Grid 12) := box27686_30_gram1807_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1807_run32_eq : (box27686_30_gram1807_run0.bind (run row27686Orientation.signs 32 0x63b996b8b3988673763287a1984063b996b8b3988471903186219840819382739173807387a184719031917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a19174819397839173)) = box27686_30_gram1807_run32 := by decide +kernel

private def box27686_30_gram1807_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1807_run32.bind (run row27686Orientation.signs 18 0x63b996b8b3988673763287a1984063b996b8b39884719031862198408193827391738073))).map Grid.toRows)
private def box27686_30_gram1807_run64 : Option (Grid 12) := box27686_30_gram1807_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1807_run64_eq : (box27686_30_gram1807_run32.bind (run row27686Orientation.signs 18 0x63b996b8b3988673763287a1984063b996b8b39884719031862198408193827391738073)) = box27686_30_gram1807_run64 := by decide +kernel

private theorem box27686_30_gram1807_run : box27686_30_gram1806_left.bind (run row27686Orientation.signs 82 0x63b996b8b3988673763287a1984063b996b8b3988471903186219840819382739173807387a184719031917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a161a59174819397839173a653635287a191748193978352739173217387a14031327091748493819397838573765391436372a37153714371703132709840) = box27686_30_gram1807_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x63b996b8b3988673763287a1984063b996b8b3988471903186219840819382739173807387a184719031917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a161a59174819397839173a653635287a191748193978352739173217387a14031327091748493819397838573765391436372a37153714371703132709840 box27686_30_gram1807_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x63b996b8b3988673763287a1984063b996b8b3988471903186219840819382739173807387a184719031917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a19174819397839173 box27686_30_gram1807_run32_eq (box27686_30_gram1807_run64_eq))

private def box27686_30_gram1807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1807_run64 0 0 1 10 (91626854615041) false).map Grid.toRows)
private def box27686_30_gram1807_left : Option (Grid 12) := box27686_30_gram1807_leftRows.map Grid.ofRows
private theorem box27686_30_gram1807_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1807_run64 0 0 1 10 (91626854615041) false = box27686_30_gram1807_left := by decide +kernel

private def box27686_30_gram1807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1807_run64 0 0 1 10 (91626854615041) true).map Grid.toRows)
private def box27686_30_gram1807_right : Option (Grid 12) := box27686_30_gram1807_rightRows.map Grid.ofRows
private theorem box27686_30_gram1807_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1807_run64 0 0 1 10 (91626854615041) true = box27686_30_gram1807_right := by decide +kernel

private def box27686_30_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1807_left.bind (run row27686Orientation.signs 26 0x86b996b898b696a5a97486739573a6536352763253719541973163b996b89174a983978386735273763287a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1808_run0 : Option (Grid 12) := box27686_30_gram1808_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1808_run0_eq : (box27686_30_gram1807_left.bind (run row27686Orientation.signs 26 0x86b996b898b696a5a97486739573a6536352763253719541973163b996b89174a983978386735273763287a175a154a1a471a371)) = box27686_30_gram1808_run0 := by decide +kernel

private theorem box27686_30_gram1808_run : box27686_30_gram1807_left.bind (run row27686Orientation.signs 26 0x86b996b898b696a5a97486739573a6536352763253719541973163b996b89174a983978386735273763287a175a154a1a471a371) = box27686_30_gram1808_run0 :=
  box27686_30_gram1808_run0_eq

def box27686_30_gram1808 : Tree 12 := .close 26 0x86b996b898b696a5a97486739573a6536352763253719541973163b996b89174a983978386735273763287a175a154a1a471a371
private theorem box27686_30_gram1808_checked : box27686_30_gram1808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1807_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1808_run (by decide +kernel)

private def box27686_30_gram1809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1807_right.bind (run row27686Orientation.signs 29 0x70627681608186b996b861a5a68561758193857396715341973186217621984061a5a685617591749783857382738073763287a185a175a154a1))).map Grid.toRows)
private def box27686_30_gram1809_run0 : Option (Grid 12) := box27686_30_gram1809_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1809_run0_eq : (box27686_30_gram1807_right.bind (run row27686Orientation.signs 29 0x70627681608186b996b861a5a68561758193857396715341973186217621984061a5a685617591749783857382738073763287a185a175a154a1)) = box27686_30_gram1809_run0 := by decide +kernel

private theorem box27686_30_gram1809_run : box27686_30_gram1807_right.bind (run row27686Orientation.signs 29 0x70627681608186b996b861a5a68561758193857396715341973186217621984061a5a685617591749783857382738073763287a185a175a154a1) = box27686_30_gram1809_run0 :=
  box27686_30_gram1809_run0_eq

def box27686_30_gram1809 : Tree 12 := .close 29 0x70627681608186b996b861a5a68561758193857396715341973186217621984061a5a685617591749783857382738073763287a185a175a154a1
private theorem box27686_30_gram1809_checked : box27686_30_gram1809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1807_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1809_run (by decide +kernel)

def box27686_30_gram1807 : Tree 12 := .split 82 0x63b996b8b3988673763287a1984063b996b8b3988471903186219840819382739173807387a184719031917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a161a59174819397839173a653635287a191748193978352739173217387a14031327091748493819397838573765391436372a37153714371703132709840 1 10 (91626854615041) box27686_30_gram1808 box27686_30_gram1809
private theorem box27686_30_gram1807_checked : box27686_30_gram1807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1806_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1807_run box27686_30_gram1807_left_eq box27686_30_gram1807_right_eq box27686_30_gram1808_checked box27686_30_gram1809_checked

private def box27686_30_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1806_right.bind (run row27686Orientation.signs 32 0x9174819397839173817387a1917481939783817387a1917481939783817387a1917481939783817387a191749783817387a181939174978387a1819391749783635287a1857181935273917321734031327091748493978363725371437170313270))).map Grid.toRows)
private def box27686_30_gram1810_run0 : Option (Grid 12) := box27686_30_gram1810_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1810_run0_eq : (box27686_30_gram1806_right.bind (run row27686Orientation.signs 32 0x9174819397839173817387a1917481939783817387a1917481939783817387a1917481939783817387a191749783817387a181939174978387a1819391749783635287a1857181935273917321734031327091748493978363725371437170313270)) = box27686_30_gram1810_run0 := by decide +kernel

private def box27686_30_gram1810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1810_run0.bind (run row27686Orientation.signs 17 0x9174819397839173817387a1917481939783817387a1917481939783817387a19174))).map Grid.toRows)
private def box27686_30_gram1810_run32 : Option (Grid 12) := box27686_30_gram1810_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1810_run32_eq : (box27686_30_gram1810_run0.bind (run row27686Orientation.signs 17 0x9174819397839173817387a1917481939783817387a1917481939783817387a19174)) = box27686_30_gram1810_run32 := by decide +kernel

private theorem box27686_30_gram1810_run : box27686_30_gram1806_right.bind (run row27686Orientation.signs 49 0x9174819397839173817387a1917481939783817387a1917481939783817387a1917481939783817387a191749783817387a181939174978387a1819391749783635287a1857181935273917321734031327091748493978363725371437170313270) = box27686_30_gram1810_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x9174819397839173817387a1917481939783817387a1917481939783817387a1917481939783817387a191749783817387a181939174978387a1819391749783635287a1857181935273917321734031327091748493978363725371437170313270 box27686_30_gram1810_run0_eq (box27686_30_gram1810_run32_eq)

private def box27686_30_gram1810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1810_run32 0 0 1 10 (91626854615041) false).map Grid.toRows)
private def box27686_30_gram1810_left : Option (Grid 12) := box27686_30_gram1810_leftRows.map Grid.ofRows
private theorem box27686_30_gram1810_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1810_run32 0 0 1 10 (91626854615041) false = box27686_30_gram1810_left := by decide +kernel

private def box27686_30_gram1810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1810_run32 0 0 1 10 (91626854615041) true).map Grid.toRows)
private def box27686_30_gram1810_right : Option (Grid 12) := box27686_30_gram1810_rightRows.map Grid.ofRows
private theorem box27686_30_gram1810_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1810_run32 0 0 1 10 (91626854615041) true = box27686_30_gram1810_right := by decide +kernel

private def box27686_30_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1810_left.bind (run row27686Orientation.signs 32 0x52868265867382736352763287a185a185418490984086b963b996b8b39896a5a97481938673527381738073a6536352763287a18471637153719541534197319031984061a5a68591748193a983978385735273917381738073765387a185a175a184a154a1a471a3719031))).map Grid.toRows)
private def box27686_30_gram1811_run0 : Option (Grid 12) := box27686_30_gram1811_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1811_run0_eq : (box27686_30_gram1810_left.bind (run row27686Orientation.signs 32 0x52868265867382736352763287a185a185418490984086b963b996b8b39896a5a97481938673527381738073a6536352763287a18471637153719541534197319031984061a5a68591748193a983978385735273917381738073765387a185a175a184a154a1a471a3719031)) = box27686_30_gram1811_run0 := by decide +kernel

private def box27686_30_gram1811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1811_run0.bind (run row27686Orientation.signs 22 0x52868265867382736352763287a185a185418490984086b963b996b8b39896a5a97481938673527381738073))).map Grid.toRows)
private def box27686_30_gram1811_run32 : Option (Grid 12) := box27686_30_gram1811_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1811_run32_eq : (box27686_30_gram1811_run0.bind (run row27686Orientation.signs 22 0x52868265867382736352763287a185a185418490984086b963b996b8b39896a5a97481938673527381738073)) = box27686_30_gram1811_run32 := by decide +kernel

private theorem box27686_30_gram1811_run : box27686_30_gram1810_left.bind (run row27686Orientation.signs 54 0x52868265867382736352763287a185a185418490984086b963b996b8b39896a5a97481938673527381738073a6536352763287a18471637153719541534197319031984061a5a68591748193a983978385735273917381738073765387a185a175a184a154a1a471a3719031) = box27686_30_gram1811_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x52868265867382736352763287a185a185418490984086b963b996b8b39896a5a97481938673527381738073a6536352763287a18471637153719541534197319031984061a5a68591748193a983978385735273917381738073765387a185a175a184a154a1a471a3719031 box27686_30_gram1811_run0_eq (box27686_30_gram1811_run32_eq)

def box27686_30_gram1811 : Tree 12 := .close 54 0x52868265867382736352763287a185a185418490984086b963b996b8b39896a5a97481938673527381738073a6536352763287a18471637153719541534197319031984061a5a68591748193a983978385735273917381738073765387a185a175a184a154a1a471a3719031
private theorem box27686_30_gram1811_checked : box27686_30_gram1811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1810_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1811_run (by decide +kernel)

private def box27686_30_gram1812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1810_right.bind (run row27686Orientation.signs 32 0x409898b6967186718471762186b996b861758193967186217621984061a5917480739753a65363525371954153419031978382735273765387a175a154a1a4718471a371))).map Grid.toRows)
private def box27686_30_gram1812_run0 : Option (Grid 12) := box27686_30_gram1812_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1812_run0_eq : (box27686_30_gram1810_right.bind (run row27686Orientation.signs 32 0x409898b6967186718471762186b996b861758193967186217621984061a5917480739753a65363525371954153419031978382735273765387a175a154a1a4718471a371)) = box27686_30_gram1812_run0 := by decide +kernel

private def box27686_30_gram1812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1812_run0.bind (run row27686Orientation.signs 2 0x409898b6))).map Grid.toRows)
private def box27686_30_gram1812_run32 : Option (Grid 12) := box27686_30_gram1812_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1812_run32_eq : (box27686_30_gram1812_run0.bind (run row27686Orientation.signs 2 0x409898b6)) = box27686_30_gram1812_run32 := by decide +kernel

private theorem box27686_30_gram1812_run : box27686_30_gram1810_right.bind (run row27686Orientation.signs 34 0x409898b6967186718471762186b996b861758193967186217621984061a5917480739753a65363525371954153419031978382735273765387a175a154a1a4718471a371) = box27686_30_gram1812_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x409898b6967186718471762186b996b861758193967186217621984061a5917480739753a65363525371954153419031978382735273765387a175a154a1a4718471a371 box27686_30_gram1812_run0_eq (box27686_30_gram1812_run32_eq)

def box27686_30_gram1812 : Tree 12 := .close 34 0x409898b6967186718471762186b996b861758193967186217621984061a5917480739753a65363525371954153419031978382735273765387a175a154a1a4718471a371
private theorem box27686_30_gram1812_checked : box27686_30_gram1812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1810_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1812_run (by decide +kernel)

def box27686_30_gram1810 : Tree 12 := .split 49 0x9174819397839173817387a1917481939783817387a1917481939783817387a1917481939783817387a191749783817387a181939174978387a1819391749783635287a1857181935273917321734031327091748493978363725371437170313270 1 10 (91626854615041) box27686_30_gram1811 box27686_30_gram1812
private theorem box27686_30_gram1810_checked : box27686_30_gram1810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1806_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1810_run box27686_30_gram1810_left_eq box27686_30_gram1810_right_eq box27686_30_gram1811_checked box27686_30_gram1812_checked

def box27686_30_gram1806 : Tree 12 := .split 30 0x87a181939174978387a1819376539174978387a181939174978387a184a1819398409143437140318490984084a743a7807387a175a1a471a3717031 3 7 (74600751203487) box27686_30_gram1807 box27686_30_gram1810
private theorem box27686_30_gram1806_checked : box27686_30_gram1806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1805_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1806_run box27686_30_gram1806_left_eq box27686_30_gram1806_right_eq box27686_30_gram1807_checked box27686_30_gram1810_checked

private def box27686_30_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1805_right.bind (run row27686Orientation.signs 6 0x63723270765375a1a4717031))).map Grid.toRows)
private def box27686_30_gram1813_run0 : Option (Grid 12) := box27686_30_gram1813_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1813_run0_eq : (box27686_30_gram1805_right.bind (run row27686Orientation.signs 6 0x63723270765375a1a4717031)) = box27686_30_gram1813_run0 := by decide +kernel

private theorem box27686_30_gram1813_run : box27686_30_gram1805_right.bind (run row27686Orientation.signs 6 0x63723270765375a1a4717031) = box27686_30_gram1813_run0 :=
  box27686_30_gram1813_run0_eq

private def box27686_30_gram1813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1813_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram1813_left : Option (Grid 12) := box27686_30_gram1813_leftRows.map Grid.ofRows
private theorem box27686_30_gram1813_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1813_run0 0 0 3 7 (74600751203487) false = box27686_30_gram1813_left := by decide +kernel

private def box27686_30_gram1813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1813_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram1813_right : Option (Grid 12) := box27686_30_gram1813_rightRows.map Grid.ofRows
private theorem box27686_30_gram1813_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1813_run0 0 0 3 7 (74600751203487) true = box27686_30_gram1813_right := by decide +kernel

private def box27686_30_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1813_left.bind (run row27686Orientation.signs 14 0x84a78573217376536352615287a1327052738173217387a153717031))).map Grid.toRows)
private def box27686_30_gram1814_run0 : Option (Grid 12) := box27686_30_gram1814_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1814_run0_eq : (box27686_30_gram1813_left.bind (run row27686Orientation.signs 14 0x84a78573217376536352615287a1327052738173217387a153717031)) = box27686_30_gram1814_run0 := by decide +kernel

private theorem box27686_30_gram1814_run : box27686_30_gram1813_left.bind (run row27686Orientation.signs 14 0x84a78573217376536352615287a1327052738173217387a153717031) = box27686_30_gram1814_run0 :=
  box27686_30_gram1814_run0_eq

private def box27686_30_gram1814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1814_run0 0 0 1 10 (91626854615041) false).map Grid.toRows)
private def box27686_30_gram1814_left : Option (Grid 12) := box27686_30_gram1814_leftRows.map Grid.ofRows
private theorem box27686_30_gram1814_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1814_run0 0 0 1 10 (91626854615041) false = box27686_30_gram1814_left := by decide +kernel

private def box27686_30_gram1814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1814_run0 0 0 1 10 (91626854615041) true).map Grid.toRows)
private def box27686_30_gram1814_right : Option (Grid 12) := box27686_30_gram1814_rightRows.map Grid.ofRows
private theorem box27686_30_gram1814_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1814_run0 0 0 1 10 (91626854615041) true = box27686_30_gram1814_right := by decide +kernel

private def box27686_30_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1814_left.bind (run row27686Orientation.signs 32 0x61a5a6856175a97497838573817387a185a1762161a5a68561758573817387a185a17621984061754051762161a5a685817380735073a653635287a185a184a154715371a2735273817387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram1815_run0 : Option (Grid 12) := box27686_30_gram1815_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1815_run0_eq : (box27686_30_gram1814_left.bind (run row27686Orientation.signs 32 0x61a5a6856175a97497838573817387a185a1762161a5a68561758573817387a185a17621984061754051762161a5a685817380735073a653635287a185a184a154715371a2735273817387a175a1a471a371)) = box27686_30_gram1815_run0 := by decide +kernel

private def box27686_30_gram1815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1815_run0.bind (run row27686Orientation.signs 9 0x61a5a6856175a97497838573817387a185a1))).map Grid.toRows)
private def box27686_30_gram1815_run32 : Option (Grid 12) := box27686_30_gram1815_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1815_run32_eq : (box27686_30_gram1815_run0.bind (run row27686Orientation.signs 9 0x61a5a6856175a97497838573817387a185a1)) = box27686_30_gram1815_run32 := by decide +kernel

private theorem box27686_30_gram1815_run : box27686_30_gram1814_left.bind (run row27686Orientation.signs 41 0x61a5a6856175a97497838573817387a185a1762161a5a68561758573817387a185a17621984061754051762161a5a685817380735073a653635287a185a184a154715371a2735273817387a175a1a471a371) = box27686_30_gram1815_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a5a6856175a97497838573817387a185a1762161a5a68561758573817387a185a17621984061754051762161a5a685817380735073a653635287a185a184a154715371a2735273817387a175a1a471a371 box27686_30_gram1815_run0_eq (box27686_30_gram1815_run32_eq)

private def box27686_30_gram1815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1815_run32 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1815_left : Option (Grid 12) := box27686_30_gram1815_leftRows.map Grid.ofRows
private theorem box27686_30_gram1815_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1815_run32 0 0 1 7 (-35352679045231) false = box27686_30_gram1815_left := by decide +kernel

private def box27686_30_gram1815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1815_run32 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1815_right : Option (Grid 12) := box27686_30_gram1815_rightRows.map Grid.ofRows
private theorem box27686_30_gram1815_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1815_run32 0 0 1 7 (-35352679045231) true = box27686_30_gram1815_right := by decide +kernel

private def box27686_30_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1815_left.bind (run row27686Orientation.signs 17 0x98b6984396718671847143719731762196b843a76175917487a175a184a18671a471))).map Grid.toRows)
private def box27686_30_gram1816_run0 : Option (Grid 12) := box27686_30_gram1816_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1816_run0_eq : (box27686_30_gram1815_left.bind (run row27686Orientation.signs 17 0x98b6984396718671847143719731762196b843a76175917487a175a184a18671a471)) = box27686_30_gram1816_run0 := by decide +kernel

private theorem box27686_30_gram1816_run : box27686_30_gram1815_left.bind (run row27686Orientation.signs 17 0x98b6984396718671847143719731762196b843a76175917487a175a184a18671a471) = box27686_30_gram1816_run0 :=
  box27686_30_gram1816_run0_eq

def box27686_30_gram1816 : Tree 12 := .close 17 0x98b6984396718671847143719731762196b843a76175917487a175a184a18671a471
private theorem box27686_30_gram1816_checked : box27686_30_gram1816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1815_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1816_run (by decide +kernel)

private def box27686_30_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1815_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967597836352763287a1867163715371954176213270984096b863a861a5a685617598a385735273817321738073914387a175a184a154a18671a4715471a3715371437140717031a6217621))).map Grid.toRows)
private def box27686_30_gram1817_run0 : Option (Grid 12) := box27686_30_gram1817_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1817_run0_eq : (box27686_30_gram1815_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967597836352763287a1867163715371954176213270984096b863a861a5a685617598a385735273817321738073914387a175a184a154a18671a4715471a3715371437140717031a6217621)) = box27686_30_gram1817_run0 := by decide +kernel

private def box27686_30_gram1817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1817_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967597836352763287a18671))).map Grid.toRows)
private def box27686_30_gram1817_run32 : Option (Grid 12) := box27686_30_gram1817_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1817_run32_eq : (box27686_30_gram1817_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967597836352763287a18671)) = box27686_30_gram1817_run32 := by decide +kernel

private theorem box27686_30_gram1817_run : box27686_30_gram1815_right.bind (run row27686Orientation.signs 42 0x63b996b8b39898b6967597836352763287a1867163715371954176213270984096b863a861a5a685617598a385735273817321738073914387a175a184a154a18671a4715471a3715371437140717031a6217621) = box27686_30_gram1817_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b6967597836352763287a1867163715371954176213270984096b863a861a5a685617598a385735273817321738073914387a175a184a154a18671a4715471a3715371437140717031a6217621 box27686_30_gram1817_run0_eq (box27686_30_gram1817_run32_eq)

def box27686_30_gram1817 : Tree 12 := .close 42 0x63b996b8b39898b6967597836352763287a1867163715371954176213270984096b863a861a5a685617598a385735273817321738073914387a175a184a154a18671a4715471a3715371437140717031a6217621
private theorem box27686_30_gram1817_checked : box27686_30_gram1817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1815_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1817_run (by decide +kernel)

def box27686_30_gram1815 : Tree 12 := .split 41 0x61a5a6856175a97497838573817387a185a1762161a5a68561758573817387a185a17621984061754051762161a5a685817380735073a653635287a185a184a154715371a2735273817387a175a1a471a371 1 7 (-35352679045231) box27686_30_gram1816 box27686_30_gram1817
private theorem box27686_30_gram1815_checked : box27686_30_gram1815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1814_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1815_run box27686_30_gram1815_left_eq box27686_30_gram1815_right_eq box27686_30_gram1816_checked box27686_30_gram1817_checked

private def box27686_30_gram1818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1814_right.bind (run row27686Orientation.signs 32 0x96b86175867176216175762161a5a685617585a17621984061a5a68561758173807387a185a184a1817387a1405195417621617581735073914387a154715371762143a76175817387a175a154a1a471a3717621))).map Grid.toRows)
private def box27686_30_gram1818_run0 : Option (Grid 12) := box27686_30_gram1818_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1818_run0_eq : (box27686_30_gram1814_right.bind (run row27686Orientation.signs 32 0x96b86175867176216175762161a5a685617585a17621984061a5a68561758173807387a185a184a1817387a1405195417621617581735073914387a154715371762143a76175817387a175a154a1a471a3717621)) = box27686_30_gram1818_run0 := by decide +kernel

private def box27686_30_gram1818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1818_run0.bind (run row27686Orientation.signs 10 0x96b86175867176216175762161a5a685617585a1))).map Grid.toRows)
private def box27686_30_gram1818_run32 : Option (Grid 12) := box27686_30_gram1818_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1818_run32_eq : (box27686_30_gram1818_run0.bind (run row27686Orientation.signs 10 0x96b86175867176216175762161a5a685617585a1)) = box27686_30_gram1818_run32 := by decide +kernel

private theorem box27686_30_gram1818_run : box27686_30_gram1814_right.bind (run row27686Orientation.signs 42 0x96b86175867176216175762161a5a685617585a17621984061a5a68561758173807387a185a184a1817387a1405195417621617581735073914387a154715371762143a76175817387a175a154a1a471a3717621) = box27686_30_gram1818_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b86175867176216175762161a5a685617585a17621984061a5a68561758173807387a185a184a1817387a1405195417621617581735073914387a154715371762143a76175817387a175a154a1a471a3717621 box27686_30_gram1818_run0_eq (box27686_30_gram1818_run32_eq)

private def box27686_30_gram1818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1818_run32 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1818_left : Option (Grid 12) := box27686_30_gram1818_leftRows.map Grid.ofRows
private theorem box27686_30_gram1818_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1818_run32 0 0 1 7 (-35352679045231) false = box27686_30_gram1818_left := by decide +kernel

private def box27686_30_gram1818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1818_run32 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1818_right : Option (Grid 12) := box27686_30_gram1818_rightRows.map Grid.ofRows
private theorem box27686_30_gram1818_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1818_run32 0 0 1 7 (-35352679045231) true = box27686_30_gram1818_right := by decide +kernel

private def box27686_30_gram1819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1818_left.bind (run row27686Orientation.signs 13 0x98b69671867197317621984061759174978387a175a184a1a471))).map Grid.toRows)
private def box27686_30_gram1819_run0 : Option (Grid 12) := box27686_30_gram1819_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1819_run0_eq : (box27686_30_gram1818_left.bind (run row27686Orientation.signs 13 0x98b69671867197317621984061759174978387a175a184a1a471)) = box27686_30_gram1819_run0 := by decide +kernel

private theorem box27686_30_gram1819_run : box27686_30_gram1818_left.bind (run row27686Orientation.signs 13 0x98b69671867197317621984061759174978387a175a184a1a471) = box27686_30_gram1819_run0 :=
  box27686_30_gram1819_run0_eq

def box27686_30_gram1819 : Tree 12 := .close 13 0x98b69671867197317621984061759174978387a175a184a1a471
private theorem box27686_30_gram1819_checked : box27686_30_gram1819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1818_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1819_run (by decide +kernel)

private def box27686_30_gram1820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1818_right.bind (run row27686Orientation.signs 32 0x80648073607287a184a164a1a681768140515031a6218490649086b996b898b661a5a68596756175957497838573a273817380735073607287a175a160818671a471647154715371407170317621))).map Grid.toRows)
private def box27686_30_gram1820_run0 : Option (Grid 12) := box27686_30_gram1820_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1820_run0_eq : (box27686_30_gram1818_right.bind (run row27686Orientation.signs 32 0x80648073607287a184a164a1a681768140515031a6218490649086b996b898b661a5a68596756175957497838573a273817380735073607287a175a160818671a471647154715371407170317621)) = box27686_30_gram1820_run0 := by decide +kernel

private def box27686_30_gram1820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1820_run0.bind (run row27686Orientation.signs 7 0x80648073607287a184a164a1a681))).map Grid.toRows)
private def box27686_30_gram1820_run32 : Option (Grid 12) := box27686_30_gram1820_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1820_run32_eq : (box27686_30_gram1820_run0.bind (run row27686Orientation.signs 7 0x80648073607287a184a164a1a681)) = box27686_30_gram1820_run32 := by decide +kernel

private theorem box27686_30_gram1820_run : box27686_30_gram1818_right.bind (run row27686Orientation.signs 39 0x80648073607287a184a164a1a681768140515031a6218490649086b996b898b661a5a68596756175957497838573a273817380735073607287a175a160818671a471647154715371407170317621) = box27686_30_gram1820_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x80648073607287a184a164a1a681768140515031a6218490649086b996b898b661a5a68596756175957497838573a273817380735073607287a175a160818671a471647154715371407170317621 box27686_30_gram1820_run0_eq (box27686_30_gram1820_run32_eq)

def box27686_30_gram1820 : Tree 12 := .close 39 0x80648073607287a184a164a1a681768140515031a6218490649086b996b898b661a5a68596756175957497838573a273817380735073607287a175a160818671a471647154715371407170317621
private theorem box27686_30_gram1820_checked : box27686_30_gram1820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1818_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1820_run (by decide +kernel)

def box27686_30_gram1818 : Tree 12 := .split 42 0x96b86175867176216175762161a5a685617585a17621984061a5a68561758173807387a185a184a1817387a1405195417621617581735073914387a154715371762143a76175817387a175a154a1a471a3717621 1 7 (-35352679045231) box27686_30_gram1819 box27686_30_gram1820
private theorem box27686_30_gram1818_checked : box27686_30_gram1818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1814_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1818_run box27686_30_gram1818_left_eq box27686_30_gram1818_right_eq box27686_30_gram1819_checked box27686_30_gram1820_checked

def box27686_30_gram1814 : Tree 12 := .split 14 0x84a78573217376536352615287a1327052738173217387a153717031 1 10 (91626854615041) box27686_30_gram1815 box27686_30_gram1818
private theorem box27686_30_gram1814_checked : box27686_30_gram1814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1813_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1814_run box27686_30_gram1814_left_eq box27686_30_gram1814_right_eq box27686_30_gram1815_checked box27686_30_gram1818_checked

private def box27686_30_gram1821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1813_right.bind (run row27686Orientation.signs 28 0x61757621617576216175817387a176216175817387a17621617576216175762161a581732173a6537653635287a132705273a37153717031))).map Grid.toRows)
private def box27686_30_gram1821_run0 : Option (Grid 12) := box27686_30_gram1821_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1821_run0_eq : (box27686_30_gram1813_right.bind (run row27686Orientation.signs 28 0x61757621617576216175817387a176216175817387a17621617576216175762161a581732173a6537653635287a132705273a37153717031)) = box27686_30_gram1821_run0 := by decide +kernel

private theorem box27686_30_gram1821_run : box27686_30_gram1813_right.bind (run row27686Orientation.signs 28 0x61757621617576216175817387a176216175817387a17621617576216175762161a581732173a6537653635287a132705273a37153717031) = box27686_30_gram1821_run0 :=
  box27686_30_gram1821_run0_eq

private def box27686_30_gram1821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1821_run0 0 0 1 10 (91626854615041) false).map Grid.toRows)
private def box27686_30_gram1821_left : Option (Grid 12) := box27686_30_gram1821_leftRows.map Grid.ofRows
private theorem box27686_30_gram1821_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1821_run0 0 0 1 10 (91626854615041) false = box27686_30_gram1821_left := by decide +kernel

private def box27686_30_gram1821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1821_run0 0 0 1 10 (91626854615041) true).map Grid.toRows)
private def box27686_30_gram1821_right : Option (Grid 12) := box27686_30_gram1821_rightRows.map Grid.ofRows
private theorem box27686_30_gram1821_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1821_run0 0 0 1 10 (91626854615041) true = box27686_30_gram1821_right := by decide +kernel

private def box27686_30_gram1822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1821_left.bind (run row27686Orientation.signs 27 0x96b86175a974978387a186717621984061758173807387a195418173914387a184a154714051762184a743a76175507375a154a1a471))).map Grid.toRows)
private def box27686_30_gram1822_run0 : Option (Grid 12) := box27686_30_gram1822_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1822_run0_eq : (box27686_30_gram1821_left.bind (run row27686Orientation.signs 27 0x96b86175a974978387a186717621984061758173807387a195418173914387a184a154714051762184a743a76175507375a154a1a471)) = box27686_30_gram1822_run0 := by decide +kernel

private theorem box27686_30_gram1822_run : box27686_30_gram1821_left.bind (run row27686Orientation.signs 27 0x96b86175a974978387a186717621984061758173807387a195418173914387a184a154714051762184a743a76175507375a154a1a471) = box27686_30_gram1822_run0 :=
  box27686_30_gram1822_run0_eq

private def box27686_30_gram1822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1822_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1822_left : Option (Grid 12) := box27686_30_gram1822_leftRows.map Grid.ofRows
private theorem box27686_30_gram1822_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1822_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram1822_left := by decide +kernel

private def box27686_30_gram1822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1822_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1822_right : Option (Grid 12) := box27686_30_gram1822_rightRows.map Grid.ofRows
private theorem box27686_30_gram1822_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1822_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram1822_right := by decide +kernel

private def box27686_30_gram1823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1822_left.bind (run row27686Orientation.signs 18 0x98b696759783984396718671847143719541762143a76175917487a175a184a154a1a471))).map Grid.toRows)
private def box27686_30_gram1823_run0 : Option (Grid 12) := box27686_30_gram1823_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1823_run0_eq : (box27686_30_gram1822_left.bind (run row27686Orientation.signs 18 0x98b696759783984396718671847143719541762143a76175917487a175a184a154a1a471)) = box27686_30_gram1823_run0 := by decide +kernel

private theorem box27686_30_gram1823_run : box27686_30_gram1822_left.bind (run row27686Orientation.signs 18 0x98b696759783984396718671847143719541762143a76175917487a175a184a154a1a471) = box27686_30_gram1823_run0 :=
  box27686_30_gram1823_run0_eq

def box27686_30_gram1823 : Tree 12 := .close 18 0x98b696759783984396718671847143719541762143a76175917487a175a184a154a1a471
private theorem box27686_30_gram1823_checked : box27686_30_gram1823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1822_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1823_run (by decide +kernel)

private def box27686_30_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1822_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759783635287a186715371954176213270984096b898b696756175957498a35273817321738073914387a175a184a154a18671a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_30_gram1824_run0 : Option (Grid 12) := box27686_30_gram1824_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1824_run0_eq : (box27686_30_gram1822_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759783635287a186715371954176213270984096b898b696756175957498a35273817321738073914387a175a184a154a18671a4715471a3715371437170317621)) = box27686_30_gram1824_run0 := by decide +kernel

private def box27686_30_gram1824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1824_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675))).map Grid.toRows)
private def box27686_30_gram1824_run32 : Option (Grid 12) := box27686_30_gram1824_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1824_run32_eq : (box27686_30_gram1824_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675)) = box27686_30_gram1824_run32 := by decide +kernel

private theorem box27686_30_gram1824_run : box27686_30_gram1822_right.bind (run row27686Orientation.signs 37 0x63b996b8b39898b696759783635287a186715371954176213270984096b898b696756175957498a35273817321738073914387a175a184a154a18671a4715471a3715371437170317621) = box27686_30_gram1824_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b696759783635287a186715371954176213270984096b898b696756175957498a35273817321738073914387a175a184a154a18671a4715471a3715371437170317621 box27686_30_gram1824_run0_eq (box27686_30_gram1824_run32_eq)

def box27686_30_gram1824 : Tree 12 := .close 37 0x63b996b8b39898b696759783635287a186715371954176213270984096b898b696756175957498a35273817321738073914387a175a184a154a18671a4715471a3715371437170317621
private theorem box27686_30_gram1824_checked : box27686_30_gram1824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1822_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1824_run (by decide +kernel)

def box27686_30_gram1822 : Tree 12 := .split 27 0x96b86175a974978387a186717621984061758173807387a195418173914387a184a154714051762184a743a76175507375a154a1a471 1 7 (-35352679045231) box27686_30_gram1823 box27686_30_gram1824
private theorem box27686_30_gram1822_checked : box27686_30_gram1822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1821_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1822_run box27686_30_gram1822_left_eq box27686_30_gram1822_right_eq box27686_30_gram1823_checked box27686_30_gram1824_checked

private def box27686_30_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1821_right.bind (run row27686Orientation.signs 32 0x86b996b898b65286617596718671762186b996b898b661a5a685978391739671867186b996b898b6617597838273917396718671762196b898b6617597839173967186717621984096b898b697838173807387a185a184a19671867196b898b66175978396718671762196b898b661759783967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a184a186717621984061758173807387a184a140515031762161758573527381735073914387a154715371762184a743a76175817387a175a154a1a471a3717621))).map Grid.toRows)
private def box27686_30_gram1825_run0 : Option (Grid 12) := box27686_30_gram1825_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1825_run0_eq : (box27686_30_gram1821_right.bind (run row27686Orientation.signs 32 0x86b996b898b65286617596718671762186b996b898b661a5a685978391739671867186b996b898b6617597838273917396718671762196b898b6617597839173967186717621984096b898b697838173807387a185a184a19671867196b898b66175978396718671762196b898b661759783967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a184a186717621984061758173807387a184a140515031762161758573527381735073914387a154715371762184a743a76175817387a175a154a1a471a3717621)) = box27686_30_gram1825_run0 := by decide +kernel

private def box27686_30_gram1825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1825_run0.bind (run row27686Orientation.signs 32 0x86b996b898b65286617596718671762186b996b898b661a5a685978391739671867186b996b898b6617597838273917396718671762196b898b6617597839173967186717621984096b898b697838173807387a185a184a19671867196b898b66175978396718671762196b898b661759783967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a1))).map Grid.toRows)
private def box27686_30_gram1825_run32 : Option (Grid 12) := box27686_30_gram1825_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1825_run32_eq : (box27686_30_gram1825_run0.bind (run row27686Orientation.signs 32 0x86b996b898b65286617596718671762186b996b898b661a5a685978391739671867186b996b898b6617597838273917396718671762196b898b6617597839173967186717621984096b898b697838173807387a185a184a19671867196b898b66175978396718671762196b898b661759783967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a1)) = box27686_30_gram1825_run32 := by decide +kernel

private def box27686_30_gram1825_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1825_run32.bind (run row27686Orientation.signs 32 0x86b996b898b65286617596718671762186b996b898b661a5a685978391739671867186b996b898b6617597838273917396718671762196b898b6617597839173967186717621984096b898b697838173807387a185a184a19671867196b8))).map Grid.toRows)
private def box27686_30_gram1825_run64 : Option (Grid 12) := box27686_30_gram1825_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1825_run64_eq : (box27686_30_gram1825_run32.bind (run row27686Orientation.signs 32 0x86b996b898b65286617596718671762186b996b898b661a5a685978391739671867186b996b898b6617597838273917396718671762196b898b6617597839173967186717621984096b898b697838173807387a185a184a19671867196b8)) = box27686_30_gram1825_run64 := by decide +kernel

private def box27686_30_gram1825_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1825_run64.bind (run row27686Orientation.signs 15 0x86b996b898b65286617596718671762186b996b898b661a5a68597839173))).map Grid.toRows)
private def box27686_30_gram1825_run96 : Option (Grid 12) := box27686_30_gram1825_run96Rows.map Grid.ofRows
private theorem box27686_30_gram1825_run96_eq : (box27686_30_gram1825_run64.bind (run row27686Orientation.signs 15 0x86b996b898b65286617596718671762186b996b898b661a5a68597839173)) = box27686_30_gram1825_run96 := by decide +kernel

private theorem box27686_30_gram1825_run : box27686_30_gram1821_right.bind (run row27686Orientation.signs 111 0x86b996b898b65286617596718671762186b996b898b661a5a685978391739671867186b996b898b6617597838273917396718671762196b898b6617597839173967186717621984096b898b697838173807387a185a184a19671867196b898b66175978396718671762196b898b661759783967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a184a186717621984061758173807387a184a140515031762161758573527381735073914387a154715371762184a743a76175817387a175a154a1a471a3717621) = box27686_30_gram1825_run96 :=
  run_from_eq row27686Orientation.signs 32 79 0x86b996b898b65286617596718671762186b996b898b661a5a685978391739671867186b996b898b6617597838273917396718671762196b898b6617597839173967186717621984096b898b697838173807387a185a184a19671867196b898b66175978396718671762196b898b661759783967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a184a186717621984061758173807387a184a140515031762161758573527381735073914387a154715371762184a743a76175817387a175a154a1a471a3717621 box27686_30_gram1825_run0_eq (run_from_eq row27686Orientation.signs 32 47 0x86b996b898b65286617596718671762186b996b898b661a5a685978391739671867186b996b898b6617597838273917396718671762196b898b6617597839173967186717621984096b898b697838173807387a185a184a19671867196b898b66175978396718671762196b898b661759783967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a1 box27686_30_gram1825_run32_eq (run_from_eq row27686Orientation.signs 32 15 0x86b996b898b65286617596718671762186b996b898b661a5a685978391739671867186b996b898b6617597838273917396718671762196b898b6617597839173967186717621984096b898b697838173807387a185a184a19671867196b8 box27686_30_gram1825_run64_eq (box27686_30_gram1825_run96_eq)))

private def box27686_30_gram1825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1825_run96 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1825_left : Option (Grid 12) := box27686_30_gram1825_leftRows.map Grid.ofRows
private theorem box27686_30_gram1825_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1825_run96 0 0 1 7 (-35352679045231) false = box27686_30_gram1825_left := by decide +kernel

private def box27686_30_gram1825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1825_run96 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1825_right : Option (Grid 12) := box27686_30_gram1825_rightRows.map Grid.ofRows
private theorem box27686_30_gram1825_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1825_run96 0 0 1 7 (-35352679045231) true = box27686_30_gram1825_right := by decide +kernel

private def box27686_30_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1825_left.bind (run row27686Orientation.signs 3 0x706276816081))).map Grid.toRows)
private def box27686_30_gram1826_run0 : Option (Grid 12) := box27686_30_gram1826_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1826_run0_eq : (box27686_30_gram1825_left.bind (run row27686Orientation.signs 3 0x706276816081)) = box27686_30_gram1826_run0 := by decide +kernel

private theorem box27686_30_gram1826_run : box27686_30_gram1825_left.bind (run row27686Orientation.signs 3 0x706276816081) = box27686_30_gram1826_run0 :=
  box27686_30_gram1826_run0_eq

def box27686_30_gram1826 : Tree 12 := .close 3 0x706276816081
private theorem box27686_30_gram1826_checked : box27686_30_gram1826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1825_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1826_run (by decide +kernel)

private def box27686_30_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1825_right.bind (run row27686Orientation.signs 6 0x7652753275a1768153717621))).map Grid.toRows)
private def box27686_30_gram1827_run0 : Option (Grid 12) := box27686_30_gram1827_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1827_run0_eq : (box27686_30_gram1825_right.bind (run row27686Orientation.signs 6 0x7652753275a1768153717621)) = box27686_30_gram1827_run0 := by decide +kernel

private theorem box27686_30_gram1827_run : box27686_30_gram1825_right.bind (run row27686Orientation.signs 6 0x7652753275a1768153717621) = box27686_30_gram1827_run0 :=
  box27686_30_gram1827_run0_eq

def box27686_30_gram1827 : Tree 12 := .close 6 0x7652753275a1768153717621
private theorem box27686_30_gram1827_checked : box27686_30_gram1827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1825_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1827_run (by decide +kernel)

def box27686_30_gram1825 : Tree 12 := .split 111 0x86b996b898b65286617596718671762186b996b898b661a5a685978391739671867186b996b898b6617597838273917396718671762196b898b6617597839173967186717621984096b898b697838173807387a185a184a19671867196b898b66175978396718671762196b898b661759783967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a184a186717621984061758173807387a184a140515031762161758573527381735073914387a154715371762184a743a76175817387a175a154a1a471a3717621 1 7 (-35352679045231) box27686_30_gram1826 box27686_30_gram1827
private theorem box27686_30_gram1825_checked : box27686_30_gram1825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1821_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1825_run box27686_30_gram1825_left_eq box27686_30_gram1825_right_eq box27686_30_gram1826_checked box27686_30_gram1827_checked

def box27686_30_gram1821 : Tree 12 := .split 28 0x61757621617576216175817387a176216175817387a17621617576216175762161a581732173a6537653635287a132705273a37153717031 1 10 (91626854615041) box27686_30_gram1822 box27686_30_gram1825
private theorem box27686_30_gram1821_checked : box27686_30_gram1821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1813_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1821_run box27686_30_gram1821_left_eq box27686_30_gram1821_right_eq box27686_30_gram1822_checked box27686_30_gram1825_checked

def box27686_30_gram1813 : Tree 12 := .split 6 0x63723270765375a1a4717031 3 7 (74600751203487) box27686_30_gram1814 box27686_30_gram1821
private theorem box27686_30_gram1813_checked : box27686_30_gram1813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1805_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1813_run box27686_30_gram1813_left_eq box27686_30_gram1813_right_eq box27686_30_gram1814_checked box27686_30_gram1821_checked

def box27686_30_gram1805 : Tree 12 := .split 1 0x6372 1 7 (-40828986136859) box27686_30_gram1806 box27686_30_gram1813
theorem box27686_30_gram1805_checked : box27686_30_gram1805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1787_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1805_run box27686_30_gram1805_left_eq box27686_30_gram1805_right_eq box27686_30_gram1806_checked box27686_30_gram1813_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
