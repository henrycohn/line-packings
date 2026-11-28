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
private def box27686_30_gram2365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2345_right.bind (run row27686Orientation.signs 3 0x507397317031))).map Grid.toRows)
private def box27686_30_gram2365_run0 : Option (Grid 12) := box27686_30_gram2365_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2365_run0_eq : (box27686_30_gram2345_right.bind (run row27686Orientation.signs 3 0x507397317031)) = box27686_30_gram2365_run0 := by decide +kernel

private theorem box27686_30_gram2365_run : box27686_30_gram2345_right.bind (run row27686Orientation.signs 3 0x507397317031) = box27686_30_gram2365_run0 :=
  box27686_30_gram2365_run0_eq

private def box27686_30_gram2365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2365_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram2365_left : Option (Grid 12) := box27686_30_gram2365_leftRows.map Grid.ofRows
private theorem box27686_30_gram2365_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2365_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2365_left := by decide +kernel

private def box27686_30_gram2365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2365_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram2365_right : Option (Grid 12) := box27686_30_gram2365_rightRows.map Grid.ofRows
private theorem box27686_30_gram2365_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2365_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2365_right := by decide +kernel

private def box27686_30_gram2366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2365_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_30_gram2366_run0 : Option (Grid 12) := box27686_30_gram2366_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2366_run0_eq : (box27686_30_gram2365_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_30_gram2366_run0 := by decide +kernel

private theorem box27686_30_gram2366_run : box27686_30_gram2365_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_30_gram2366_run0 :=
  box27686_30_gram2366_run0_eq

private def box27686_30_gram2366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2366_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2366_left : Option (Grid 12) := box27686_30_gram2366_leftRows.map Grid.ofRows
private theorem box27686_30_gram2366_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2366_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram2366_left := by decide +kernel

private def box27686_30_gram2366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2366_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2366_right : Option (Grid 12) := box27686_30_gram2366_rightRows.map Grid.ofRows
private theorem box27686_30_gram2366_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2366_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram2366_right := by decide +kernel

private def box27686_30_gram2367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2366_left.bind (run row27686Orientation.signs 32 0x71a8879381939873917397319174978387a1819391739174978387a181939173978398739840974084a787a384938073a341403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_30_gram2367_run0 : Option (Grid 12) := box27686_30_gram2367_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2367_run0_eq : (box27686_30_gram2366_left.bind (run row27686Orientation.signs 32 0x71a8879381939873917397319174978387a1819391739174978387a181939173978398739840974084a787a384938073a341403187a39143a471a37143717031)) = box27686_30_gram2367_run0 := by decide +kernel

private theorem box27686_30_gram2367_run : box27686_30_gram2366_left.bind (run row27686Orientation.signs 32 0x71a8879381939873917397319174978387a1819391739174978387a181939173978398739840974084a787a384938073a341403187a39143a471a37143717031) = box27686_30_gram2367_run0 :=
  box27686_30_gram2367_run0_eq

def box27686_30_gram2367 : Tree 12 := .close 32 0x71a8879381939873917397319174978387a1819391739174978387a181939173978398739840974084a787a384938073a341403187a39143a471a37143717031
private theorem box27686_30_gram2367_checked : box27686_30_gram2367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2366_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2367_run (by decide +kernel)

private def box27686_30_gram2368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2366_right.bind (run row27686Orientation.signs 27 0x98408471807387a1819398408073847181939840849398a084a0a94084a787a3a0738073a341403187a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram2368_run0 : Option (Grid 12) := box27686_30_gram2368_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2368_run0_eq : (box27686_30_gram2366_right.bind (run row27686Orientation.signs 27 0x98408471807387a1819398408073847181939840849398a084a0a94084a787a3a0738073a341403187a3914375a1a471a37143717031)) = box27686_30_gram2368_run0 := by decide +kernel

private theorem box27686_30_gram2368_run : box27686_30_gram2366_right.bind (run row27686Orientation.signs 27 0x98408471807387a1819398408073847181939840849398a084a0a94084a787a3a0738073a341403187a3914375a1a471a37143717031) = box27686_30_gram2368_run0 :=
  box27686_30_gram2368_run0_eq

private def box27686_30_gram2368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2368_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2368_left : Option (Grid 12) := box27686_30_gram2368_leftRows.map Grid.ofRows
private theorem box27686_30_gram2368_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2368_run0 0 0 3 7 (62869152204140) false = box27686_30_gram2368_left := by decide +kernel

private def box27686_30_gram2368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2368_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2368_right : Option (Grid 12) := box27686_30_gram2368_rightRows.map Grid.ofRows
private theorem box27686_30_gram2368_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2368_run0 0 0 3 7 (62869152204140) true = box27686_30_gram2368_right := by decide +kernel

private def box27686_30_gram2369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2368_left.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b5719571b398b19852b6b265b1849174819397839873b5738273917387a184a1b781b2818741b398b198b1849174b79381939783b18398738273917387a184718741b3989174819397839873917387a1917481939783917387a1974081939783527321739843904387a184a1847140313270849381939143537143717031))).map Grid.toRows)
private def box27686_30_gram2369_run0 : Option (Grid 12) := box27686_30_gram2369_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2369_run0_eq : (box27686_30_gram2368_left.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b5719571b398b19852b6b265b1849174819397839873b5738273917387a184a1b781b2818741b398b198b1849174b79381939783b18398738273917387a184718741b3989174819397839873917387a1917481939783917387a1974081939783527321739843904387a184a1847140313270849381939143537143717031)) = box27686_30_gram2369_run0 := by decide +kernel

private def box27686_30_gram2369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2369_run0.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b5719571b398b19852b6b265b1849174819397839873b5738273917387a184a1b781b2818741b398b198b1849174b79381939783b18398738273917387a1))).map Grid.toRows)
private def box27686_30_gram2369_run32 : Option (Grid 12) := box27686_30_gram2369_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2369_run32_eq : (box27686_30_gram2369_run0.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b5719571b398b19852b6b265b1849174819397839873b5738273917387a184a1b781b2818741b398b198b1849174b79381939783b18398738273917387a1)) = box27686_30_gram2369_run32 := by decide +kernel

private def box27686_30_gram2369_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2369_run32.bind (run row27686Orientation.signs 7 0x97b5b7959783b753b56287a1b781))).map Grid.toRows)
private def box27686_30_gram2369_run64 : Option (Grid 12) := box27686_30_gram2369_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2369_run64_eq : (box27686_30_gram2369_run32.bind (run row27686Orientation.signs 7 0x97b5b7959783b753b56287a1b781)) = box27686_30_gram2369_run64 := by decide +kernel

private theorem box27686_30_gram2369_run : box27686_30_gram2368_left.bind (run row27686Orientation.signs 71 0x97b5b7959783b753b56287a1b781b281b5719571b398b19852b6b265b1849174819397839873b5738273917387a184a1b781b2818741b398b198b1849174b79381939783b18398738273917387a184718741b3989174819397839873917387a1917481939783917387a1974081939783527321739843904387a184a1847140313270849381939143537143717031) = box27686_30_gram2369_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x97b5b7959783b753b56287a1b781b281b5719571b398b19852b6b265b1849174819397839873b5738273917387a184a1b781b2818741b398b198b1849174b79381939783b18398738273917387a184718741b3989174819397839873917387a1917481939783917387a1974081939783527321739843904387a184a1847140313270849381939143537143717031 box27686_30_gram2369_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x97b5b7959783b753b56287a1b781b281b5719571b398b19852b6b265b1849174819397839873b5738273917387a184a1b781b2818741b398b198b1849174b79381939783b18398738273917387a1 box27686_30_gram2369_run32_eq (box27686_30_gram2369_run64_eq))

def box27686_30_gram2369 : Tree 12 := .close 71 0x97b5b7959783b753b56287a1b781b281b5719571b398b19852b6b265b1849174819397839873b5738273917387a184a1b781b2818741b398b198b1849174b79381939783b18398738273917387a184718741b3989174819397839873917387a1917481939783917387a1974081939783527321739843904387a184a1847140313270849381939143537143717031
private theorem box27686_30_gram2369_checked : box27686_30_gram2369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2368_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2369_run (by decide +kernel)

private def box27686_30_gram2370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2368_right.bind (run row27686Orientation.signs 32 0xb094b453b562b062605254a14391b2819031b398b19852b6b265917497839873b573827387a1b781b481b281827197418741b398b198b7938193b1839873827391739731b398b18491749783987387a181939173917497835273217387a184a15031327097408493819391435371437132717031))).map Grid.toRows)
private def box27686_30_gram2370_run0 : Option (Grid 12) := box27686_30_gram2370_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2370_run0_eq : (box27686_30_gram2368_right.bind (run row27686Orientation.signs 32 0xb094b453b562b062605254a14391b2819031b398b19852b6b265917497839873b573827387a1b781b481b281827197418741b398b198b7938193b1839873827391739731b398b18491749783987387a181939173917497835273217387a184a15031327097408493819391435371437132717031)) = box27686_30_gram2370_run0 := by decide +kernel

private def box27686_30_gram2370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2370_run0.bind (run row27686Orientation.signs 26 0xb094b453b562b062605254a14391b2819031b398b19852b6b265917497839873b573827387a1b781b481b281827197418741b398))).map Grid.toRows)
private def box27686_30_gram2370_run32 : Option (Grid 12) := box27686_30_gram2370_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2370_run32_eq : (box27686_30_gram2370_run0.bind (run row27686Orientation.signs 26 0xb094b453b562b062605254a14391b2819031b398b19852b6b265917497839873b573827387a1b781b481b281827197418741b398)) = box27686_30_gram2370_run32 := by decide +kernel

private theorem box27686_30_gram2370_run : box27686_30_gram2368_right.bind (run row27686Orientation.signs 58 0xb094b453b562b062605254a14391b2819031b398b19852b6b265917497839873b573827387a1b781b481b281827197418741b398b198b7938193b1839873827391739731b398b18491749783987387a181939173917497835273217387a184a15031327097408493819391435371437132717031) = box27686_30_gram2370_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb094b453b562b062605254a14391b2819031b398b19852b6b265917497839873b573827387a1b781b481b281827197418741b398b198b7938193b1839873827391739731b398b18491749783987387a181939173917497835273217387a184a15031327097408493819391435371437132717031 box27686_30_gram2370_run0_eq (box27686_30_gram2370_run32_eq)

def box27686_30_gram2370 : Tree 12 := .close 58 0xb094b453b562b062605254a14391b2819031b398b19852b6b265917497839873b573827387a1b781b481b281827197418741b398b198b7938193b1839873827391739731b398b18491749783987387a181939173917497835273217387a184a15031327097408493819391435371437132717031
private theorem box27686_30_gram2370_checked : box27686_30_gram2370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2368_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2370_run (by decide +kernel)

def box27686_30_gram2368 : Tree 12 := .split 27 0x98408471807387a1819398408073847181939840849398a084a0a94084a787a3a0738073a341403187a3914375a1a471a37143717031 3 7 (62869152204140) box27686_30_gram2369 box27686_30_gram2370
private theorem box27686_30_gram2368_checked : box27686_30_gram2368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2366_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2368_run box27686_30_gram2368_left_eq box27686_30_gram2368_right_eq box27686_30_gram2369_checked box27686_30_gram2370_checked

def box27686_30_gram2366 : Tree 12 := .split 1 0xa051 1 7 (-84639442869885) box27686_30_gram2367 box27686_30_gram2368
private theorem box27686_30_gram2366_checked : box27686_30_gram2366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2365_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2366_run box27686_30_gram2366_left_eq box27686_30_gram2366_right_eq box27686_30_gram2367_checked box27686_30_gram2368_checked

private theorem box27686_30_gram2371_run : box27686_30_gram2365_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2365_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2365_right

private def box27686_30_gram2371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2365_right 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2371_left : Option (Grid 12) := box27686_30_gram2371_leftRows.map Grid.ofRows
private theorem box27686_30_gram2371_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2365_right 0 0 1 7 (-84639442869885) false = box27686_30_gram2371_left := by decide +kernel

private def box27686_30_gram2371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2365_right 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2371_right : Option (Grid 12) := box27686_30_gram2371_rightRows.map Grid.ofRows
private theorem box27686_30_gram2371_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2365_right 0 0 1 7 (-84639442869885) true = box27686_30_gram2371_right := by decide +kernel

private def box27686_30_gram2372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2371_left.bind (run row27686Orientation.signs 19 0x98a0a9408073a05150319840974084a787a38073a341403175a1a47163715371437132717031))).map Grid.toRows)
private def box27686_30_gram2372_run0 : Option (Grid 12) := box27686_30_gram2372_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2372_run0_eq : (box27686_30_gram2371_left.bind (run row27686Orientation.signs 19 0x98a0a9408073a05150319840974084a787a38073a341403175a1a47163715371437132717031)) = box27686_30_gram2372_run0 := by decide +kernel

private theorem box27686_30_gram2372_run : box27686_30_gram2371_left.bind (run row27686Orientation.signs 19 0x98a0a9408073a05150319840974084a787a38073a341403175a1a47163715371437132717031) = box27686_30_gram2372_run0 :=
  box27686_30_gram2372_run0_eq

private def box27686_30_gram2372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2372_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2372_left : Option (Grid 12) := box27686_30_gram2372_leftRows.map Grid.ofRows
private theorem box27686_30_gram2372_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2372_run0 0 0 3 7 (62869152204140) false = box27686_30_gram2372_left := by decide +kernel

private def box27686_30_gram2372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2372_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2372_right : Option (Grid 12) := box27686_30_gram2372_rightRows.map Grid.ofRows
private theorem box27686_30_gram2372_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2372_run0 0 0 3 7 (62869152204140) true = box27686_30_gram2372_right := by decide +kernel

private def box27686_30_gram2373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2372_left.bind (run row27686Orientation.signs 10 0x987387a36372a341327097402173537143717031))).map Grid.toRows)
private def box27686_30_gram2373_run0 : Option (Grid 12) := box27686_30_gram2373_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2373_run0_eq : (box27686_30_gram2372_left.bind (run row27686Orientation.signs 10 0x987387a36372a341327097402173537143717031)) = box27686_30_gram2373_run0 := by decide +kernel

private theorem box27686_30_gram2373_run : box27686_30_gram2372_left.bind (run row27686Orientation.signs 10 0x987387a36372a341327097402173537143717031) = box27686_30_gram2373_run0 :=
  box27686_30_gram2373_run0_eq

private def box27686_30_gram2373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2373_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2373_left : Option (Grid 12) := box27686_30_gram2373_leftRows.map Grid.ofRows
private theorem box27686_30_gram2373_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2373_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2373_left := by decide +kernel

private def box27686_30_gram2373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2373_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2373_right : Option (Grid 12) := box27686_30_gram2373_rightRows.map Grid.ofRows
private theorem box27686_30_gram2373_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2373_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2373_right := by decide +kernel

private def box27686_30_gram2374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2373_left.bind (run row27686Orientation.signs 32 0x862186b996b861a581938273a621862121a086b961a5917498a387a396a387938193a9839783a27382739173a073a65363525371a341a940a67597a387a390a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2374_run0 : Option (Grid 12) := box27686_30_gram2374_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2374_run0_eq : (box27686_30_gram2373_left.bind (run row27686Orientation.signs 32 0x862186b996b861a581938273a621862121a086b961a5917498a387a396a387938193a9839783a27382739173a073a65363525371a341a940a67597a387a390a3a9835273a07375a1a471a051a341)) = box27686_30_gram2374_run0 := by decide +kernel

private def box27686_30_gram2374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2374_run0.bind (run row27686Orientation.signs 7 0x862186b996b861a581938273a621))).map Grid.toRows)
private def box27686_30_gram2374_run32 : Option (Grid 12) := box27686_30_gram2374_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2374_run32_eq : (box27686_30_gram2374_run0.bind (run row27686Orientation.signs 7 0x862186b996b861a581938273a621)) = box27686_30_gram2374_run32 := by decide +kernel

private theorem box27686_30_gram2374_run : box27686_30_gram2373_left.bind (run row27686Orientation.signs 39 0x862186b996b861a581938273a621862121a086b961a5917498a387a396a387938193a9839783a27382739173a073a65363525371a341a940a67597a387a390a3a9835273a07375a1a471a051a341) = box27686_30_gram2374_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x862186b996b861a581938273a621862121a086b961a5917498a387a396a387938193a9839783a27382739173a073a65363525371a341a940a67597a387a390a3a9835273a07375a1a471a051a341 box27686_30_gram2374_run0_eq (box27686_30_gram2374_run32_eq)

def box27686_30_gram2374 : Tree 12 := .close 39 0x862186b996b861a581938273a621862121a086b961a5917498a387a396a387938193a9839783a27382739173a073a65363525371a341a940a67597a387a390a3a9835273a07375a1a471a051a341
private theorem box27686_30_gram2374_checked : box27686_30_gram2374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2373_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2374_run (by decide +kernel)

private def box27686_30_gram2375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2373_right.bind (run row27686Orientation.signs 32 0x8162826186b996b861a598a396a38193827391736352a621862121a03270a94086b961a598a387a396a390a38193a9839783a273827352739173a653635253717051a341a940a67587a390a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2375_run0 : Option (Grid 12) := box27686_30_gram2375_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2375_run0_eq : (box27686_30_gram2373_right.bind (run row27686Orientation.signs 32 0x8162826186b996b861a598a396a38193827391736352a621862121a03270a94086b961a598a387a396a390a38193a9839783a273827352739173a653635253717051a341a940a67587a390a3a9835273a07375a1a471a051a341)) = box27686_30_gram2375_run0 := by decide +kernel

private def box27686_30_gram2375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2375_run0.bind (run row27686Orientation.signs 13 0x8162826186b996b861a598a396a38193827391736352a6218621))).map Grid.toRows)
private def box27686_30_gram2375_run32 : Option (Grid 12) := box27686_30_gram2375_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2375_run32_eq : (box27686_30_gram2375_run0.bind (run row27686Orientation.signs 13 0x8162826186b996b861a598a396a38193827391736352a6218621)) = box27686_30_gram2375_run32 := by decide +kernel

private theorem box27686_30_gram2375_run : box27686_30_gram2373_right.bind (run row27686Orientation.signs 45 0x8162826186b996b861a598a396a38193827391736352a621862121a03270a94086b961a598a387a396a390a38193a9839783a273827352739173a653635253717051a341a940a67587a390a3a9835273a07375a1a471a051a341) = box27686_30_gram2375_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x8162826186b996b861a598a396a38193827391736352a621862121a03270a94086b961a598a387a396a390a38193a9839783a273827352739173a653635253717051a341a940a67587a390a3a9835273a07375a1a471a051a341 box27686_30_gram2375_run0_eq (box27686_30_gram2375_run32_eq)

def box27686_30_gram2375 : Tree 12 := .close 45 0x8162826186b996b861a598a396a38193827391736352a621862121a03270a94086b961a598a387a396a390a38193a9839783a273827352739173a653635253717051a341a940a67587a390a3a9835273a07375a1a471a051a341
private theorem box27686_30_gram2375_checked : box27686_30_gram2375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2373_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2375_run (by decide +kernel)

def box27686_30_gram2373 : Tree 12 := .split 10 0x987387a36372a341327097402173537143717031 1 10 (136536296550634) box27686_30_gram2374 box27686_30_gram2375
private theorem box27686_30_gram2373_checked : box27686_30_gram2373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2372_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2373_run box27686_30_gram2373_left_eq box27686_30_gram2373_right_eq box27686_30_gram2374_checked box27686_30_gram2375_checked

private def box27686_30_gram2376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2372_right.bind (run row27686Orientation.signs 32 0x409898b696718621762186b996b861a59671a621862186b961a596759673957396719571a62176216321617576219840974061a57632a62184a082a08273907380737653635261529740213087a38793a2735273a0736372a3414031327084938193987391436371537143713271705175317031))).map Grid.toRows)
private def box27686_30_gram2376_run0 : Option (Grid 12) := box27686_30_gram2376_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2376_run0_eq : (box27686_30_gram2372_right.bind (run row27686Orientation.signs 32 0x409898b696718621762186b996b861a59671a621862186b961a596759673957396719571a62176216321617576219840974061a57632a62184a082a08273907380737653635261529740213087a38793a2735273a0736372a3414031327084938193987391436371537143713271705175317031)) = box27686_30_gram2376_run0 := by decide +kernel

private def box27686_30_gram2376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2376_run0.bind (run row27686Orientation.signs 26 0x409898b696718621762186b996b861a59671a621862186b961a596759673957396719571a62176216321617576219840974061a5))).map Grid.toRows)
private def box27686_30_gram2376_run32 : Option (Grid 12) := box27686_30_gram2376_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2376_run32_eq : (box27686_30_gram2376_run0.bind (run row27686Orientation.signs 26 0x409898b696718621762186b996b861a59671a621862186b961a596759673957396719571a62176216321617576219840974061a5)) = box27686_30_gram2376_run32 := by decide +kernel

private theorem box27686_30_gram2376_run : box27686_30_gram2372_right.bind (run row27686Orientation.signs 58 0x409898b696718621762186b996b861a59671a621862186b961a596759673957396719571a62176216321617576219840974061a57632a62184a082a08273907380737653635261529740213087a38793a2735273a0736372a3414031327084938193987391436371537143713271705175317031) = box27686_30_gram2376_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x409898b696718621762186b996b861a59671a621862186b961a596759673957396719571a62176216321617576219840974061a57632a62184a082a08273907380737653635261529740213087a38793a2735273a0736372a3414031327084938193987391436371537143713271705175317031 box27686_30_gram2376_run0_eq (box27686_30_gram2376_run32_eq)

def box27686_30_gram2376 : Tree 12 := .close 58 0x409898b696718621762186b996b861a59671a621862186b961a596759673957396719571a62176216321617576219840974061a57632a62184a082a08273907380737653635261529740213087a38793a2735273a0736372a3414031327084938193987391436371537143713271705175317031
private theorem box27686_30_gram2376_checked : box27686_30_gram2376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2372_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2376_run (by decide +kernel)

def box27686_30_gram2372 : Tree 12 := .split 19 0x98a0a9408073a05150319840974084a787a38073a341403175a1a47163715371437132717031 3 7 (62869152204140) box27686_30_gram2373 box27686_30_gram2376
private theorem box27686_30_gram2372_checked : box27686_30_gram2372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2371_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2372_run box27686_30_gram2372_left_eq box27686_30_gram2372_right_eq box27686_30_gram2373_checked box27686_30_gram2376_checked

private def box27686_30_gram2377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2371_right.bind (run row27686Orientation.signs 3 0x75a1a4716371))).map Grid.toRows)
private def box27686_30_gram2377_run0 : Option (Grid 12) := box27686_30_gram2377_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2377_run0_eq : (box27686_30_gram2371_right.bind (run row27686Orientation.signs 3 0x75a1a4716371)) = box27686_30_gram2377_run0 := by decide +kernel

private theorem box27686_30_gram2377_run : box27686_30_gram2371_right.bind (run row27686Orientation.signs 3 0x75a1a4716371) = box27686_30_gram2377_run0 :=
  box27686_30_gram2377_run0_eq

private def box27686_30_gram2377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2377_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2377_left : Option (Grid 12) := box27686_30_gram2377_leftRows.map Grid.ofRows
private theorem box27686_30_gram2377_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2377_run0 0 0 3 7 (62869152204140) false = box27686_30_gram2377_left := by decide +kernel

private def box27686_30_gram2377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2377_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2377_right : Option (Grid 12) := box27686_30_gram2377_rightRows.map Grid.ofRows
private theorem box27686_30_gram2377_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2377_run0 0 0 3 7 (62869152204140) true = box27686_30_gram2377_right := by decide +kernel

private def box27686_30_gram2378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2377_left.bind (run row27686Orientation.signs 15 0x98409740217380739043637250314031327084a787a3a371537143717031))).map Grid.toRows)
private def box27686_30_gram2378_run0 : Option (Grid 12) := box27686_30_gram2378_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2378_run0_eq : (box27686_30_gram2377_left.bind (run row27686Orientation.signs 15 0x98409740217380739043637250314031327084a787a3a371537143717031)) = box27686_30_gram2378_run0 := by decide +kernel

private theorem box27686_30_gram2378_run : box27686_30_gram2377_left.bind (run row27686Orientation.signs 15 0x98409740217380739043637250314031327084a787a3a371537143717031) = box27686_30_gram2378_run0 :=
  box27686_30_gram2378_run0_eq

private def box27686_30_gram2378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2378_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2378_left : Option (Grid 12) := box27686_30_gram2378_leftRows.map Grid.ofRows
private theorem box27686_30_gram2378_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2378_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2378_left := by decide +kernel

private def box27686_30_gram2378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2378_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2378_right : Option (Grid 12) := box27686_30_gram2378_rightRows.map Grid.ofRows
private theorem box27686_30_gram2378_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2378_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2378_right := by decide +kernel

private def box27686_30_gram2379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2378_left.bind (run row27686Orientation.signs 32 0x98b6967598a3a9839783763296719571a3418621762186b963a996b861a598a396a38193827391436352a621862132a0a940974086b943a761a598a387a396a38193a9839873a27382735273a65376539143904363525371a341403132a0a94043a7a67587a3527375a182a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2379_run0 : Option (Grid 12) := box27686_30_gram2379_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2379_run0_eq : (box27686_30_gram2378_left.bind (run row27686Orientation.signs 32 0x98b6967598a3a9839783763296719571a3418621762186b963a996b861a598a396a38193827391436352a621862132a0a940974086b943a761a598a387a396a38193a9839873a27382735273a65376539143904363525371a341403132a0a94043a7a67587a3527375a182a1a471a371a051)) = box27686_30_gram2379_run0 := by decide +kernel

private def box27686_30_gram2379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2379_run0.bind (run row27686Orientation.signs 25 0x98b6967598a3a9839783763296719571a3418621762186b963a996b861a598a396a38193827391436352a621862132a0a940))).map Grid.toRows)
private def box27686_30_gram2379_run32 : Option (Grid 12) := box27686_30_gram2379_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2379_run32_eq : (box27686_30_gram2379_run0.bind (run row27686Orientation.signs 25 0x98b6967598a3a9839783763296719571a3418621762186b963a996b861a598a396a38193827391436352a621862132a0a940)) = box27686_30_gram2379_run32 := by decide +kernel

private theorem box27686_30_gram2379_run : box27686_30_gram2378_left.bind (run row27686Orientation.signs 57 0x98b6967598a3a9839783763296719571a3418621762186b963a996b861a598a396a38193827391436352a621862132a0a940974086b943a761a598a387a396a38193a9839873a27382735273a65376539143904363525371a341403132a0a94043a7a67587a3527375a182a1a471a371a051) = box27686_30_gram2379_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x98b6967598a3a9839783763296719571a3418621762186b963a996b861a598a396a38193827391436352a621862132a0a940974086b943a761a598a387a396a38193a9839873a27382735273a65376539143904363525371a341403132a0a94043a7a67587a3527375a182a1a471a371a051 box27686_30_gram2379_run0_eq (box27686_30_gram2379_run32_eq)

def box27686_30_gram2379 : Tree 12 := .close 57 0x98b6967598a3a9839783763296719571a3418621762186b963a996b861a598a396a38193827391436352a621862132a0a940974086b943a761a598a387a396a38193a9839873a27382735273a65376539143904363525371a341403132a0a94043a7a67587a3527375a182a1a471a371a051
private theorem box27686_30_gram2379_checked : box27686_30_gram2379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2378_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2379_run (by decide +kernel)

private def box27686_30_gram2380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2378_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598739671a62186217621974086b996b861a596a38193a983978398738273914363524031a621862132a0a940974043a761a587a382a381939873a27382735273a073a65376539143904363525371a341403132a043a7a67587a3527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2380_run0 : Option (Grid 12) := box27686_30_gram2380_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2380_run0_eq : (box27686_30_gram2378_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598739671a62186217621974086b996b861a596a38193a983978398738273914363524031a621862132a0a940974043a761a587a382a381939873a27382735273a073a65376539143904363525371a341403132a043a7a67587a3527375a182a1a471a051a341)) = box27686_30_gram2380_run0 := by decide +kernel

private def box27686_30_gram2380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2380_run0.bind (run row27686Orientation.signs 24 0x862186b996b898b661a598739671a62186217621974086b996b861a596a38193a983978398738273914363524031a621))).map Grid.toRows)
private def box27686_30_gram2380_run32 : Option (Grid 12) := box27686_30_gram2380_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2380_run32_eq : (box27686_30_gram2380_run0.bind (run row27686Orientation.signs 24 0x862186b996b898b661a598739671a62186217621974086b996b861a596a38193a983978398738273914363524031a621)) = box27686_30_gram2380_run32 := by decide +kernel

private theorem box27686_30_gram2380_run : box27686_30_gram2378_right.bind (run row27686Orientation.signs 56 0x862186b996b898b661a598739671a62186217621974086b996b861a596a38193a983978398738273914363524031a621862132a0a940974043a761a587a382a381939873a27382735273a073a65376539143904363525371a341403132a043a7a67587a3527375a182a1a471a051a341) = box27686_30_gram2380_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x862186b996b898b661a598739671a62186217621974086b996b861a596a38193a983978398738273914363524031a621862132a0a940974043a761a587a382a381939873a27382735273a073a65376539143904363525371a341403132a043a7a67587a3527375a182a1a471a051a341 box27686_30_gram2380_run0_eq (box27686_30_gram2380_run32_eq)

def box27686_30_gram2380 : Tree 12 := .close 56 0x862186b996b898b661a598739671a62186217621974086b996b861a596a38193a983978398738273914363524031a621862132a0a940974043a761a587a382a381939873a27382735273a073a65376539143904363525371a341403132a043a7a67587a3527375a182a1a471a051a341
private theorem box27686_30_gram2380_checked : box27686_30_gram2380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2378_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2380_run (by decide +kernel)

def box27686_30_gram2378 : Tree 12 := .split 15 0x98409740217380739043637250314031327084a787a3a371537143717031 1 10 (136536296550634) box27686_30_gram2379 box27686_30_gram2380
private theorem box27686_30_gram2378_checked : box27686_30_gram2378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2377_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2378_run box27686_30_gram2378_left_eq box27686_30_gram2378_right_eq box27686_30_gram2379_checked box27686_30_gram2380_checked

private def box27686_30_gram2381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2377_right.bind (run row27686Orientation.signs 13 0x63729840217380734031327084a787a3a3715371437132717031))).map Grid.toRows)
private def box27686_30_gram2381_run0 : Option (Grid 12) := box27686_30_gram2381_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2381_run0_eq : (box27686_30_gram2377_right.bind (run row27686Orientation.signs 13 0x63729840217380734031327084a787a3a3715371437132717031)) = box27686_30_gram2381_run0 := by decide +kernel

private theorem box27686_30_gram2381_run : box27686_30_gram2377_right.bind (run row27686Orientation.signs 13 0x63729840217380734031327084a787a3a3715371437132717031) = box27686_30_gram2381_run0 :=
  box27686_30_gram2381_run0_eq

private def box27686_30_gram2381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2381_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2381_left : Option (Grid 12) := box27686_30_gram2381_leftRows.map Grid.ofRows
private theorem box27686_30_gram2381_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2381_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2381_left := by decide +kernel

private def box27686_30_gram2381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2381_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2381_right : Option (Grid 12) := box27686_30_gram2381_rightRows.map Grid.ofRows
private theorem box27686_30_gram2381_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2381_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2381_right := by decide +kernel

private def box27686_30_gram2382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2381_left.bind (run row27686Orientation.signs 32 0x98b69671862176219840974086b996b861a5967596719571a6218621762184a021a061a58493819397839873a27382738073765391439043a051a34150314031a621974043a761a587a3a653904363525371a341a273527375a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2382_run0 : Option (Grid 12) := box27686_30_gram2382_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2382_run0_eq : (box27686_30_gram2381_left.bind (run row27686Orientation.signs 32 0x98b69671862176219840974086b996b861a5967596719571a6218621762184a021a061a58493819397839873a27382738073765391439043a051a34150314031a621974043a761a587a3a653904363525371a341a273527375a182a1a471a371)) = box27686_30_gram2382_run0 := by decide +kernel

private def box27686_30_gram2382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2382_run0.bind (run row27686Orientation.signs 16 0x98b69671862176219840974086b996b861a5967596719571a6218621762184a0))).map Grid.toRows)
private def box27686_30_gram2382_run32 : Option (Grid 12) := box27686_30_gram2382_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2382_run32_eq : (box27686_30_gram2382_run0.bind (run row27686Orientation.signs 16 0x98b69671862176219840974086b996b861a5967596719571a6218621762184a0)) = box27686_30_gram2382_run32 := by decide +kernel

private theorem box27686_30_gram2382_run : box27686_30_gram2381_left.bind (run row27686Orientation.signs 48 0x98b69671862176219840974086b996b861a5967596719571a6218621762184a021a061a58493819397839873a27382738073765391439043a051a34150314031a621974043a761a587a3a653904363525371a341a273527375a182a1a471a371) = box27686_30_gram2382_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b69671862176219840974086b996b861a5967596719571a6218621762184a021a061a58493819397839873a27382738073765391439043a051a34150314031a621974043a761a587a3a653904363525371a341a273527375a182a1a471a371 box27686_30_gram2382_run0_eq (box27686_30_gram2382_run32_eq)

def box27686_30_gram2382 : Tree 12 := .close 48 0x98b69671862176219840974086b996b861a5967596719571a6218621762184a021a061a58493819397839873a27382738073765391439043a051a34150314031a621974043a761a587a3a653904363525371a341a273527375a182a1a471a371
private theorem box27686_30_gram2382_checked : box27686_30_gram2382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2381_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2382_run (by decide +kernel)

private def box27686_30_gram2383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2381_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a59675819398738273914396719571a6218621762121a0974043a761a587a381939873a2738273765391439043a051a34150314031a621974043a761a587a3a65363525371a273527375a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2383_run0 : Option (Grid 12) := box27686_30_gram2383_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2383_run0_eq : (box27686_30_gram2381_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a59675819398738273914396719571a6218621762121a0974043a761a587a381939873a2738273765391439043a051a34150314031a621974043a761a587a3a65363525371a273527375a182a1a471a371)) = box27686_30_gram2383_run0 := by decide +kernel

private def box27686_30_gram2383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2383_run0.bind (run row27686Orientation.signs 15 0x98b696718621762186b996b861a59675819398738273914396719571a621))).map Grid.toRows)
private def box27686_30_gram2383_run32 : Option (Grid 12) := box27686_30_gram2383_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2383_run32_eq : (box27686_30_gram2383_run0.bind (run row27686Orientation.signs 15 0x98b696718621762186b996b861a59675819398738273914396719571a621)) = box27686_30_gram2383_run32 := by decide +kernel

private theorem box27686_30_gram2383_run : box27686_30_gram2381_right.bind (run row27686Orientation.signs 47 0x98b696718621762186b996b861a59675819398738273914396719571a6218621762121a0974043a761a587a381939873a2738273765391439043a051a34150314031a621974043a761a587a3a65363525371a273527375a182a1a471a371) = box27686_30_gram2383_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b696718621762186b996b861a59675819398738273914396719571a6218621762121a0974043a761a587a381939873a2738273765391439043a051a34150314031a621974043a761a587a3a65363525371a273527375a182a1a471a371 box27686_30_gram2383_run0_eq (box27686_30_gram2383_run32_eq)

def box27686_30_gram2383 : Tree 12 := .close 47 0x98b696718621762186b996b861a59675819398738273914396719571a6218621762121a0974043a761a587a381939873a2738273765391439043a051a34150314031a621974043a761a587a3a65363525371a273527375a182a1a471a371
private theorem box27686_30_gram2383_checked : box27686_30_gram2383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2381_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2383_run (by decide +kernel)

def box27686_30_gram2381 : Tree 12 := .split 13 0x63729840217380734031327084a787a3a3715371437132717031 1 10 (136536296550634) box27686_30_gram2382 box27686_30_gram2383
private theorem box27686_30_gram2381_checked : box27686_30_gram2381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2377_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2381_run box27686_30_gram2381_left_eq box27686_30_gram2381_right_eq box27686_30_gram2382_checked box27686_30_gram2383_checked

def box27686_30_gram2377 : Tree 12 := .split 3 0x75a1a4716371 3 7 (62869152204140) box27686_30_gram2378 box27686_30_gram2381
private theorem box27686_30_gram2377_checked : box27686_30_gram2377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2371_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2377_run box27686_30_gram2377_left_eq box27686_30_gram2377_right_eq box27686_30_gram2378_checked box27686_30_gram2381_checked

def box27686_30_gram2371 : Tree 12 := .split 0 0x0 1 7 (-84639442869885) box27686_30_gram2372 box27686_30_gram2377
private theorem box27686_30_gram2371_checked : box27686_30_gram2371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2365_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2371_run box27686_30_gram2371_left_eq box27686_30_gram2371_right_eq box27686_30_gram2372_checked box27686_30_gram2377_checked

def box27686_30_gram2365 : Tree 12 := .split 3 0x507397317031 1 10 (130922616308685) box27686_30_gram2366 box27686_30_gram2371
theorem box27686_30_gram2365_checked : box27686_30_gram2365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2345_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2365_run box27686_30_gram2365_left_eq box27686_30_gram2365_right_eq box27686_30_gram2366_checked box27686_30_gram2371_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
