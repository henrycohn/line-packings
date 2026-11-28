module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram2079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2063_right.bind (run row27686Orientation.signs 6 0x923040313270507343717031))).map Grid.toRows)
private def box27686_28_gram2079_run0 : Option (Grid 12) := box27686_28_gram2079_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2079_run0_eq : (box27686_28_gram2063_right.bind (run row27686Orientation.signs 6 0x923040313270507343717031)) = box27686_28_gram2079_run0 := by decide +kernel

private theorem box27686_28_gram2079_run : box27686_28_gram2063_right.bind (run row27686Orientation.signs 6 0x923040313270507343717031) = box27686_28_gram2079_run0 :=
  box27686_28_gram2079_run0_eq

private def box27686_28_gram2079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2079_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2079_left : Option (Grid 12) := box27686_28_gram2079_leftRows.map Grid.ofRows
private theorem box27686_28_gram2079_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2079_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2079_left := by decide +kernel

private def box27686_28_gram2079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2079_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2079_right : Option (Grid 12) := box27686_28_gram2079_rightRows.map Grid.ofRows
private theorem box27686_28_gram2079_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2079_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2079_right := by decide +kernel

private def box27686_28_gram2080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2079_left.bind (run row27686Orientation.signs 2 0x75a1a051))).map Grid.toRows)
private def box27686_28_gram2080_run0 : Option (Grid 12) := box27686_28_gram2080_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2080_run0_eq : (box27686_28_gram2079_left.bind (run row27686Orientation.signs 2 0x75a1a051)) = box27686_28_gram2080_run0 := by decide +kernel

private theorem box27686_28_gram2080_run : box27686_28_gram2079_left.bind (run row27686Orientation.signs 2 0x75a1a051) = box27686_28_gram2080_run0 :=
  box27686_28_gram2080_run0_eq

private def box27686_28_gram2080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2080_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2080_left : Option (Grid 12) := box27686_28_gram2080_leftRows.map Grid.ofRows
private theorem box27686_28_gram2080_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2080_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2080_left := by decide +kernel

private def box27686_28_gram2080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2080_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2080_right : Option (Grid 12) := box27686_28_gram2080_rightRows.map Grid.ofRows
private theorem box27686_28_gram2080_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2080_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2080_right := by decide +kernel

private def box27686_28_gram2081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2080_left.bind (run row27686Orientation.signs 32 0x87a187919731917481939783917387a1917498a381939783917387a19174819397839873917398a097a387a3a983a34198a0a9409840974084a787a380a38493a073985397539543914354a1a471a371537143717031))).map Grid.toRows)
private def box27686_28_gram2081_run0 : Option (Grid 12) := box27686_28_gram2081_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2081_run0_eq : (box27686_28_gram2080_left.bind (run row27686Orientation.signs 32 0x87a187919731917481939783917387a1917498a381939783917387a19174819397839873917398a097a387a3a983a34198a0a9409840974084a787a380a38493a073985397539543914354a1a471a371537143717031)) = box27686_28_gram2081_run0 := by decide +kernel

private def box27686_28_gram2081_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2081_run0.bind (run row27686Orientation.signs 11 0x87a187919731917481939783917387a1917498a38193))).map Grid.toRows)
private def box27686_28_gram2081_run32 : Option (Grid 12) := box27686_28_gram2081_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2081_run32_eq : (box27686_28_gram2081_run0.bind (run row27686Orientation.signs 11 0x87a187919731917481939783917387a1917498a38193)) = box27686_28_gram2081_run32 := by decide +kernel

private theorem box27686_28_gram2081_run : box27686_28_gram2080_left.bind (run row27686Orientation.signs 43 0x87a187919731917481939783917387a1917498a381939783917387a19174819397839873917398a097a387a3a983a34198a0a9409840974084a787a380a38493a073985397539543914354a1a471a371537143717031) = box27686_28_gram2081_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x87a187919731917481939783917387a1917498a381939783917387a19174819397839873917398a097a387a3a983a34198a0a9409840974084a787a380a38493a073985397539543914354a1a471a371537143717031 box27686_28_gram2081_run0_eq (box27686_28_gram2081_run32_eq)

def box27686_28_gram2081 : Tree 12 := .close 43 0x87a187919731917481939783917387a1917498a381939783917387a19174819397839873917398a097a387a3a983a34198a0a9409840974084a787a380a38493a073985397539543914354a1a471a371537143717031
private theorem box27686_28_gram2081_checked : box27686_28_gram2081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2080_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2081_run (by decide +kernel)

private def box27686_28_gram2082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2080_right.bind (run row27686Orientation.signs 32 0x9174819397839173807387a1847181939783917387a1917481939783917387a1917481939783917387a1917481939783917387a181939783917387a181939783917387a181939783917387a181939783987387a184938193987398a0a9409740914087a3a0738073a341403187a397539543914375a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_28_gram2082_run0 : Option (Grid 12) := box27686_28_gram2082_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2082_run0_eq : (box27686_28_gram2080_right.bind (run row27686Orientation.signs 32 0x9174819397839173807387a1847181939783917387a1917481939783917387a1917481939783917387a1917481939783917387a181939783917387a181939783917387a181939783917387a181939783987387a184938193987398a0a9409740914087a3a0738073a341403187a397539543914375a154a1a471a371537143717031)) = box27686_28_gram2082_run0 := by decide +kernel

private def box27686_28_gram2082_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2082_run0.bind (run row27686Orientation.signs 32 0x9174819397839173807387a1847181939783917387a1917481939783917387a1917481939783917387a1917481939783917387a181939783917387a1819397839173))).map Grid.toRows)
private def box27686_28_gram2082_run32 : Option (Grid 12) := box27686_28_gram2082_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2082_run32_eq : (box27686_28_gram2082_run0.bind (run row27686Orientation.signs 32 0x9174819397839173807387a1847181939783917387a1917481939783917387a1917481939783917387a1917481939783917387a181939783917387a1819397839173)) = box27686_28_gram2082_run32 := by decide +kernel

private def box27686_28_gram2082_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2082_run32.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_28_gram2082_run64 : Option (Grid 12) := box27686_28_gram2082_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2082_run64_eq : (box27686_28_gram2082_run32.bind (run row27686Orientation.signs 1 0x9174)) = box27686_28_gram2082_run64 := by decide +kernel

private theorem box27686_28_gram2082_run : box27686_28_gram2080_right.bind (run row27686Orientation.signs 65 0x9174819397839173807387a1847181939783917387a1917481939783917387a1917481939783917387a1917481939783917387a181939783917387a181939783917387a181939783917387a181939783987387a184938193987398a0a9409740914087a3a0738073a341403187a397539543914375a154a1a471a371537143717031) = box27686_28_gram2082_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x9174819397839173807387a1847181939783917387a1917481939783917387a1917481939783917387a1917481939783917387a181939783917387a181939783917387a181939783917387a181939783987387a184938193987398a0a9409740914087a3a0738073a341403187a397539543914375a154a1a471a371537143717031 box27686_28_gram2082_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x9174819397839173807387a1847181939783917387a1917481939783917387a1917481939783917387a1917481939783917387a181939783917387a1819397839173 box27686_28_gram2082_run32_eq (box27686_28_gram2082_run64_eq))

private def box27686_28_gram2082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2082_run64 0 0 3 7 (62122013767611) false).map Grid.toRows)
private def box27686_28_gram2082_left : Option (Grid 12) := box27686_28_gram2082_leftRows.map Grid.ofRows
private theorem box27686_28_gram2082_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2082_run64 0 0 3 7 (62122013767611) false = box27686_28_gram2082_left := by decide +kernel

private def box27686_28_gram2082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2082_run64 0 0 3 7 (62122013767611) true).map Grid.toRows)
private def box27686_28_gram2082_right : Option (Grid 12) := box27686_28_gram2082_rightRows.map Grid.ofRows
private theorem box27686_28_gram2082_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2082_run64 0 0 3 7 (62122013767611) true = box27686_28_gram2082_right := by decide +kernel

private def box27686_28_gram2083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2082_left.bind (run row27686Orientation.signs 32 0x71527532327052b670949783b57387a1b781b28187419031b398b198b1849174b793b193819397839873827352739173217387a184a18741403132709740b3989174849381939783917387a153714371903170319840))).map Grid.toRows)
private def box27686_28_gram2083_run0 : Option (Grid 12) := box27686_28_gram2083_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2083_run0_eq : (box27686_28_gram2082_left.bind (run row27686Orientation.signs 32 0x71527532327052b670949783b57387a1b781b28187419031b398b198b1849174b793b193819397839873827352739173217387a184a18741403132709740b3989174849381939783917387a153714371903170319840)) = box27686_28_gram2083_run0 := by decide +kernel

private def box27686_28_gram2083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2083_run0.bind (run row27686Orientation.signs 11 0x71527532327052b670949783b57387a1b781b2818741))).map Grid.toRows)
private def box27686_28_gram2083_run32 : Option (Grid 12) := box27686_28_gram2083_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2083_run32_eq : (box27686_28_gram2083_run0.bind (run row27686Orientation.signs 11 0x71527532327052b670949783b57387a1b781b2818741)) = box27686_28_gram2083_run32 := by decide +kernel

private theorem box27686_28_gram2083_run : box27686_28_gram2082_left.bind (run row27686Orientation.signs 43 0x71527532327052b670949783b57387a1b781b28187419031b398b198b1849174b793b193819397839873827352739173217387a184a18741403132709740b3989174849381939783917387a153714371903170319840) = box27686_28_gram2083_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x71527532327052b670949783b57387a1b781b28187419031b398b198b1849174b793b193819397839873827352739173217387a184a18741403132709740b3989174849381939783917387a153714371903170319840 box27686_28_gram2083_run0_eq (box27686_28_gram2083_run32_eq)

def box27686_28_gram2083 : Tree 12 := .close 43 0x71527532327052b670949783b57387a1b781b28187419031b398b198b1849174b793b193819397839873827352739173217387a184a18741403132709740b3989174849381939783917387a153714371903170319840
private theorem box27686_28_gram2083_checked : box27686_28_gram2083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2082_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2083_run (by decide +kernel)

private def box27686_28_gram2084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2082_right.bind (run row27686Orientation.signs 32 0x52b6b5735273b781b28182718741849032709810b398b198b1849174b79381939783b1839873827391732173807387a184a1874197319031b3989174849381939783917387a153714371703132709840))).map Grid.toRows)
private def box27686_28_gram2084_run0 : Option (Grid 12) := box27686_28_gram2084_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2084_run0_eq : (box27686_28_gram2082_right.bind (run row27686Orientation.signs 32 0x52b6b5735273b781b28182718741849032709810b398b198b1849174b79381939783b1839873827391732173807387a184a1874197319031b3989174849381939783917387a153714371703132709840)) = box27686_28_gram2084_run0 := by decide +kernel

private def box27686_28_gram2084_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2084_run0.bind (run row27686Orientation.signs 8 0x52b6b5735273b781b281827187418490))).map Grid.toRows)
private def box27686_28_gram2084_run32 : Option (Grid 12) := box27686_28_gram2084_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2084_run32_eq : (box27686_28_gram2084_run0.bind (run row27686Orientation.signs 8 0x52b6b5735273b781b281827187418490)) = box27686_28_gram2084_run32 := by decide +kernel

private theorem box27686_28_gram2084_run : box27686_28_gram2082_right.bind (run row27686Orientation.signs 40 0x52b6b5735273b781b28182718741849032709810b398b198b1849174b79381939783b1839873827391732173807387a184a1874197319031b3989174849381939783917387a153714371703132709840) = box27686_28_gram2084_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b5735273b781b28182718741849032709810b398b198b1849174b79381939783b1839873827391732173807387a184a1874197319031b3989174849381939783917387a153714371703132709840 box27686_28_gram2084_run0_eq (box27686_28_gram2084_run32_eq)

def box27686_28_gram2084 : Tree 12 := .close 40 0x52b6b5735273b781b28182718741849032709810b398b198b1849174b79381939783b1839873827391732173807387a184a1874197319031b3989174849381939783917387a153714371703132709840
private theorem box27686_28_gram2084_checked : box27686_28_gram2084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2082_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2084_run (by decide +kernel)

def box27686_28_gram2082 : Tree 12 := .split 65 0x9174819397839173807387a1847181939783917387a1917481939783917387a1917481939783917387a1917481939783917387a181939783917387a181939783917387a181939783917387a181939783987387a184938193987398a0a9409740914087a3a0738073a341403187a397539543914375a154a1a471a371537143717031 3 7 (62122013767611) box27686_28_gram2083 box27686_28_gram2084
private theorem box27686_28_gram2082_checked : box27686_28_gram2082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2080_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2082_run box27686_28_gram2082_left_eq box27686_28_gram2082_right_eq box27686_28_gram2083_checked box27686_28_gram2084_checked

def box27686_28_gram2080 : Tree 12 := .split 2 0x75a1a051 1 7 (-84321838097613) box27686_28_gram2081 box27686_28_gram2082
private theorem box27686_28_gram2080_checked : box27686_28_gram2080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2079_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2080_run box27686_28_gram2080_left_eq box27686_28_gram2080_right_eq box27686_28_gram2081_checked box27686_28_gram2082_checked

private def box27686_28_gram2085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2079_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_28_gram2085_run0 : Option (Grid 12) := box27686_28_gram2085_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2085_run0_eq : (box27686_28_gram2079_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_28_gram2085_run0 := by decide +kernel

private theorem box27686_28_gram2085_run : box27686_28_gram2079_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_28_gram2085_run0 :=
  box27686_28_gram2085_run0_eq

private def box27686_28_gram2085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2085_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2085_left : Option (Grid 12) := box27686_28_gram2085_leftRows.map Grid.ofRows
private theorem box27686_28_gram2085_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2085_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2085_left := by decide +kernel

private def box27686_28_gram2085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2085_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2085_right : Option (Grid 12) := box27686_28_gram2085_rightRows.map Grid.ofRows
private theorem box27686_28_gram2085_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2085_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2085_right := by decide +kernel

private def box27686_28_gram2086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2085_left.bind (run row27686Orientation.signs 21 0x9840974084a787a380a38493a0517051a3415031403198539753954375a1a47154716371537143713271))).map Grid.toRows)
private def box27686_28_gram2086_run0 : Option (Grid 12) := box27686_28_gram2086_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2086_run0_eq : (box27686_28_gram2085_left.bind (run row27686Orientation.signs 21 0x9840974084a787a380a38493a0517051a3415031403198539753954375a1a47154716371537143713271)) = box27686_28_gram2086_run0 := by decide +kernel

private theorem box27686_28_gram2086_run : box27686_28_gram2085_left.bind (run row27686Orientation.signs 21 0x9840974084a787a380a38493a0517051a3415031403198539753954375a1a47154716371537143713271) = box27686_28_gram2086_run0 :=
  box27686_28_gram2086_run0_eq

private def box27686_28_gram2086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2086_run0 0 0 3 7 (62122013767611) false).map Grid.toRows)
private def box27686_28_gram2086_left : Option (Grid 12) := box27686_28_gram2086_leftRows.map Grid.ofRows
private theorem box27686_28_gram2086_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2086_run0 0 0 3 7 (62122013767611) false = box27686_28_gram2086_left := by decide +kernel

private def box27686_28_gram2086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2086_run0 0 0 3 7 (62122013767611) true).map Grid.toRows)
private def box27686_28_gram2086_right : Option (Grid 12) := box27686_28_gram2086_rightRows.map Grid.ofRows
private theorem box27686_28_gram2086_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2086_run0 0 0 3 7 (62122013767611) true = box27686_28_gram2086_right := by decide +kernel

private def box27686_28_gram2087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2086_left.bind (run row27686Orientation.signs 32 0xa940b79387938193b183917390739740b39881939783b0839873917390738073974097a387a38793a9832173a07390436372a34140313270a940974084939143537143717031))).map Grid.toRows)
private def box27686_28_gram2087_run0 : Option (Grid 12) := box27686_28_gram2087_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2087_run0_eq : (box27686_28_gram2086_left.bind (run row27686Orientation.signs 32 0xa940b79387938193b183917390739740b39881939783b0839873917390738073974097a387a38793a9832173a07390436372a34140313270a940974084939143537143717031)) = box27686_28_gram2087_run0 := by decide +kernel

private def box27686_28_gram2087_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2087_run0.bind (run row27686Orientation.signs 3 0xa940b7938793))).map Grid.toRows)
private def box27686_28_gram2087_run32 : Option (Grid 12) := box27686_28_gram2087_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2087_run32_eq : (box27686_28_gram2087_run0.bind (run row27686Orientation.signs 3 0xa940b7938793)) = box27686_28_gram2087_run32 := by decide +kernel

private theorem box27686_28_gram2087_run : box27686_28_gram2086_left.bind (run row27686Orientation.signs 35 0xa940b79387938193b183917390739740b39881939783b0839873917390738073974097a387a38793a9832173a07390436372a34140313270a940974084939143537143717031) = box27686_28_gram2087_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa940b79387938193b183917390739740b39881939783b0839873917390738073974097a387a38793a9832173a07390436372a34140313270a940974084939143537143717031 box27686_28_gram2087_run0_eq (box27686_28_gram2087_run32_eq)

private def box27686_28_gram2087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2087_run32 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2087_left : Option (Grid 12) := box27686_28_gram2087_leftRows.map Grid.ofRows
private theorem box27686_28_gram2087_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2087_run32 0 0 1 10 (135870877542342) false = box27686_28_gram2087_left := by decide +kernel

private def box27686_28_gram2087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2087_run32 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2087_right : Option (Grid 12) := box27686_28_gram2087_rightRows.map Grid.ofRows
private theorem box27686_28_gram2087_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2087_run32 0 0 1 10 (135870877542342) true = box27686_28_gram2087_right := by decide +kernel

private def box27686_28_gram2088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2087_left.bind (run row27686Orientation.signs 7 0x93a898a3a983a940a471a051a341))).map Grid.toRows)
private def box27686_28_gram2088_run0 : Option (Grid 12) := box27686_28_gram2088_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2088_run0_eq : (box27686_28_gram2087_left.bind (run row27686Orientation.signs 7 0x93a898a3a983a940a471a051a341)) = box27686_28_gram2088_run0 := by decide +kernel

private theorem box27686_28_gram2088_run : box27686_28_gram2087_left.bind (run row27686Orientation.signs 7 0x93a898a3a983a940a471a051a341) = box27686_28_gram2088_run0 :=
  box27686_28_gram2088_run0_eq

def box27686_28_gram2088 : Tree 12 := .close 7 0x93a898a3a983a940a471a051a341
private theorem box27686_28_gram2088_checked : box27686_28_gram2088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2087_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2088_run (by decide +kernel)

private def box27686_28_gram2089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2087_right.bind (run row27686Orientation.signs 32 0xb065b573b073b763b753b56263526052b732b781b2816081b26182615031762121a0327086b9b398b19852b661a5b265b184917498a396a3b2a38193a9839783b573a273827352739173a0738073a653769296726352ba81b78153717051a34184a092a0a940b398b198a67598a397a387a392a390a3a983a2735273a073765375a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram2089_run0 : Option (Grid 12) := box27686_28_gram2089_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2089_run0_eq : (box27686_28_gram2087_right.bind (run row27686Orientation.signs 32 0xb065b573b073b763b753b56263526052b732b781b2816081b26182615031762121a0327086b9b398b19852b661a5b265b184917498a396a3b2a38193a9839783b573a273827352739173a0738073a653769296726352ba81b78153717051a34184a092a0a940b398b198a67598a397a387a392a390a3a983a2735273a073765375a1a471a051a341)) = box27686_28_gram2089_run0 := by decide +kernel

private def box27686_28_gram2089_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2089_run0.bind (run row27686Orientation.signs 32 0xb065b573b073b763b753b56263526052b732b781b2816081b26182615031762121a0327086b9b398b19852b661a5b265b184917498a396a3b2a38193a9839783b573a27382735273))).map Grid.toRows)
private def box27686_28_gram2089_run32 : Option (Grid 12) := box27686_28_gram2089_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2089_run32_eq : (box27686_28_gram2089_run0.bind (run row27686Orientation.signs 32 0xb065b573b073b763b753b56263526052b732b781b2816081b26182615031762121a0327086b9b398b19852b661a5b265b184917498a396a3b2a38193a9839783b573a27382735273)) = box27686_28_gram2089_run32 := by decide +kernel

private def box27686_28_gram2089_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2089_run32.bind (run row27686Orientation.signs 4 0xb065b573b073b763))).map Grid.toRows)
private def box27686_28_gram2089_run64 : Option (Grid 12) := box27686_28_gram2089_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2089_run64_eq : (box27686_28_gram2089_run32.bind (run row27686Orientation.signs 4 0xb065b573b073b763)) = box27686_28_gram2089_run64 := by decide +kernel

private theorem box27686_28_gram2089_run : box27686_28_gram2087_right.bind (run row27686Orientation.signs 68 0xb065b573b073b763b753b56263526052b732b781b2816081b26182615031762121a0327086b9b398b19852b661a5b265b184917498a396a3b2a38193a9839783b573a273827352739173a0738073a653769296726352ba81b78153717051a34184a092a0a940b398b198a67598a397a387a392a390a3a983a2735273a073765375a1a471a051a341) = box27686_28_gram2089_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb065b573b073b763b753b56263526052b732b781b2816081b26182615031762121a0327086b9b398b19852b661a5b265b184917498a396a3b2a38193a9839783b573a273827352739173a0738073a653769296726352ba81b78153717051a34184a092a0a940b398b198a67598a397a387a392a390a3a983a2735273a073765375a1a471a051a341 box27686_28_gram2089_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb065b573b073b763b753b56263526052b732b781b2816081b26182615031762121a0327086b9b398b19852b661a5b265b184917498a396a3b2a38193a9839783b573a27382735273 box27686_28_gram2089_run32_eq (box27686_28_gram2089_run64_eq))

def box27686_28_gram2089 : Tree 12 := .close 68 0xb065b573b073b763b753b56263526052b732b781b2816081b26182615031762121a0327086b9b398b19852b661a5b265b184917498a396a3b2a38193a9839783b573a273827352739173a0738073a653769296726352ba81b78153717051a34184a092a0a940b398b198a67598a397a387a392a390a3a983a2735273a073765375a1a471a051a341
private theorem box27686_28_gram2089_checked : box27686_28_gram2089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2087_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2089_run (by decide +kernel)

def box27686_28_gram2087 : Tree 12 := .split 35 0xa940b79387938193b183917390739740b39881939783b0839873917390738073974097a387a38793a9832173a07390436372a34140313270a940974084939143537143717031 1 10 (135870877542342) box27686_28_gram2088 box27686_28_gram2089
private theorem box27686_28_gram2087_checked : box27686_28_gram2087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2086_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2087_run box27686_28_gram2087_left_eq box27686_28_gram2087_right_eq box27686_28_gram2088_checked box27686_28_gram2089_checked

private def box27686_28_gram2090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2086_right.bind (run row27686Orientation.signs 32 0x409898b696718621762184a086b996b861a596739671a621862176219840974061a5827390738073a62161a5a62184a082a061a58793a653765363529740213087a3a2735273a0736372a34140313270849381939873807391436371537143713271705175317031))).map Grid.toRows)
private def box27686_28_gram2090_run0 : Option (Grid 12) := box27686_28_gram2090_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2090_run0_eq : (box27686_28_gram2086_right.bind (run row27686Orientation.signs 32 0x409898b696718621762184a086b996b861a596739671a621862176219840974061a5827390738073a62161a5a62184a082a061a58793a653765363529740213087a3a2735273a0736372a34140313270849381939873807391436371537143713271705175317031)) = box27686_28_gram2090_run0 := by decide +kernel

private def box27686_28_gram2090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2090_run0.bind (run row27686Orientation.signs 20 0x409898b696718621762184a086b996b861a596739671a621862176219840974061a5827390738073))).map Grid.toRows)
private def box27686_28_gram2090_run32 : Option (Grid 12) := box27686_28_gram2090_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2090_run32_eq : (box27686_28_gram2090_run0.bind (run row27686Orientation.signs 20 0x409898b696718621762184a086b996b861a596739671a621862176219840974061a5827390738073)) = box27686_28_gram2090_run32 := by decide +kernel

private theorem box27686_28_gram2090_run : box27686_28_gram2086_right.bind (run row27686Orientation.signs 52 0x409898b696718621762184a086b996b861a596739671a621862176219840974061a5827390738073a62161a5a62184a082a061a58793a653765363529740213087a3a2735273a0736372a34140313270849381939873807391436371537143713271705175317031) = box27686_28_gram2090_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409898b696718621762184a086b996b861a596739671a621862176219840974061a5827390738073a62161a5a62184a082a061a58793a653765363529740213087a3a2735273a0736372a34140313270849381939873807391436371537143713271705175317031 box27686_28_gram2090_run0_eq (box27686_28_gram2090_run32_eq)

def box27686_28_gram2090 : Tree 12 := .close 52 0x409898b696718621762184a086b996b861a596739671a621862176219840974061a5827390738073a62161a5a62184a082a061a58793a653765363529740213087a3a2735273a0736372a34140313270849381939873807391436371537143713271705175317031
private theorem box27686_28_gram2090_checked : box27686_28_gram2090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2086_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2090_run (by decide +kernel)

def box27686_28_gram2086 : Tree 12 := .split 21 0x9840974084a787a380a38493a0517051a3415031403198539753954375a1a47154716371537143713271 3 7 (62122013767611) box27686_28_gram2087 box27686_28_gram2090
private theorem box27686_28_gram2086_checked : box27686_28_gram2086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2085_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2086_run box27686_28_gram2086_left_eq box27686_28_gram2086_right_eq box27686_28_gram2087_checked box27686_28_gram2090_checked

private def box27686_28_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2085_right.bind (run row27686Orientation.signs 15 0x4031984084a787a380739753954375a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram2091_run0 : Option (Grid 12) := box27686_28_gram2091_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2091_run0_eq : (box27686_28_gram2085_right.bind (run row27686Orientation.signs 15 0x4031984084a787a380739753954375a1a4715471a3716371537143717031)) = box27686_28_gram2091_run0 := by decide +kernel

private theorem box27686_28_gram2091_run : box27686_28_gram2085_right.bind (run row27686Orientation.signs 15 0x4031984084a787a380739753954375a1a4715471a3716371537143717031) = box27686_28_gram2091_run0 :=
  box27686_28_gram2091_run0_eq

private def box27686_28_gram2091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2091_run0 0 0 3 7 (62122013767611) false).map Grid.toRows)
private def box27686_28_gram2091_left : Option (Grid 12) := box27686_28_gram2091_leftRows.map Grid.ofRows
private theorem box27686_28_gram2091_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2091_run0 0 0 3 7 (62122013767611) false = box27686_28_gram2091_left := by decide +kernel

private def box27686_28_gram2091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2091_run0 0 0 3 7 (62122013767611) true).map Grid.toRows)
private def box27686_28_gram2091_right : Option (Grid 12) := box27686_28_gram2091_rightRows.map Grid.ofRows
private theorem box27686_28_gram2091_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2091_run0 0 0 3 7 (62122013767611) true = box27686_28_gram2091_right := by decide +kernel

private def box27686_28_gram2092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2091_left.bind (run row27686Orientation.signs 25 0x81939873974087a3879321739043a3415031403132709840974084a787a384938073914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2092_run0 : Option (Grid 12) := box27686_28_gram2092_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2092_run0_eq : (box27686_28_gram2091_left.bind (run row27686Orientation.signs 25 0x81939873974087a3879321739043a3415031403132709840974084a787a384938073914390436372a3715371437170313270)) = box27686_28_gram2092_run0 := by decide +kernel

private theorem box27686_28_gram2092_run : box27686_28_gram2091_left.bind (run row27686Orientation.signs 25 0x81939873974087a3879321739043a3415031403132709840974084a787a384938073914390436372a3715371437170313270) = box27686_28_gram2092_run0 :=
  box27686_28_gram2092_run0_eq

private def box27686_28_gram2092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2092_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2092_left : Option (Grid 12) := box27686_28_gram2092_leftRows.map Grid.ofRows
private theorem box27686_28_gram2092_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2092_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2092_left := by decide +kernel

private def box27686_28_gram2092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2092_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2092_right : Option (Grid 12) := box27686_28_gram2092_rightRows.map Grid.ofRows
private theorem box27686_28_gram2092_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2092_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2092_right := by decide +kernel

private def box27686_28_gram2093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2092_left.bind (run row27686Orientation.signs 32 0x8162826186b996b861a596a3a98382736352a621862186b961a598a387a396a382735273a65363525371a34132a0a940a67587a38193a9839873a273527387a175a182a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram2093_run0 : Option (Grid 12) := box27686_28_gram2093_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2093_run0_eq : (box27686_28_gram2092_left.bind (run row27686Orientation.signs 32 0x8162826186b996b861a596a3a98382736352a621862186b961a598a387a396a382735273a65363525371a34132a0a940a67587a38193a9839873a273527387a175a182a1a471a051a341)) = box27686_28_gram2093_run0 := by decide +kernel

private def box27686_28_gram2093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2093_run0.bind (run row27686Orientation.signs 5 0x8162826186b996b861a5))).map Grid.toRows)
private def box27686_28_gram2093_run32 : Option (Grid 12) := box27686_28_gram2093_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2093_run32_eq : (box27686_28_gram2093_run0.bind (run row27686Orientation.signs 5 0x8162826186b996b861a5)) = box27686_28_gram2093_run32 := by decide +kernel

private theorem box27686_28_gram2093_run : box27686_28_gram2092_left.bind (run row27686Orientation.signs 37 0x8162826186b996b861a596a3a98382736352a621862186b961a598a387a396a382735273a65363525371a34132a0a940a67587a38193a9839873a273527387a175a182a1a471a051a341) = box27686_28_gram2093_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x8162826186b996b861a596a3a98382736352a621862186b961a598a387a396a382735273a65363525371a34132a0a940a67587a38193a9839873a273527387a175a182a1a471a051a341 box27686_28_gram2093_run0_eq (box27686_28_gram2093_run32_eq)

def box27686_28_gram2093 : Tree 12 := .close 37 0x8162826186b996b861a596a3a98382736352a621862186b961a598a387a396a382735273a65363525371a34132a0a940a67587a38193a9839873a273527387a175a182a1a471a051a341
private theorem box27686_28_gram2093_checked : box27686_28_gram2093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2092_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2093_run (by decide +kernel)

private def box27686_28_gram2094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2092_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b861a598a387a396a3987382736352a341a621862132a0a94086b943a761a587a396a38193a9839873a27382735273a0738073a6539143904363525371a34132a0a94043a7a67587a35273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram2094_run0 : Option (Grid 12) := box27686_28_gram2094_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2094_run0_eq : (box27686_28_gram2092_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b861a598a387a396a3987382736352a341a621862132a0a94086b943a761a587a396a38193a9839873a27382735273a0738073a6539143904363525371a34132a0a94043a7a67587a35273a07375a182a1a471a051a341)) = box27686_28_gram2094_run0 := by decide +kernel

private def box27686_28_gram2094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2094_run0.bind (run row27686Orientation.signs 19 0x60828072607276816081826186b996b861a598a387a396a3987382736352a341a621862132a0))).map Grid.toRows)
private def box27686_28_gram2094_run32 : Option (Grid 12) := box27686_28_gram2094_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2094_run32_eq : (box27686_28_gram2094_run0.bind (run row27686Orientation.signs 19 0x60828072607276816081826186b996b861a598a387a396a3987382736352a341a621862132a0)) = box27686_28_gram2094_run32 := by decide +kernel

private theorem box27686_28_gram2094_run : box27686_28_gram2092_right.bind (run row27686Orientation.signs 51 0x60828072607276816081826186b996b861a598a387a396a3987382736352a341a621862132a0a94086b943a761a587a396a38193a9839873a27382735273a0738073a6539143904363525371a34132a0a94043a7a67587a35273a07375a182a1a471a051a341) = box27686_28_gram2094_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x60828072607276816081826186b996b861a598a387a396a3987382736352a341a621862132a0a94086b943a761a587a396a38193a9839873a27382735273a0738073a6539143904363525371a34132a0a94043a7a67587a35273a07375a182a1a471a051a341 box27686_28_gram2094_run0_eq (box27686_28_gram2094_run32_eq)

def box27686_28_gram2094 : Tree 12 := .close 51 0x60828072607276816081826186b996b861a598a387a396a3987382736352a341a621862132a0a94086b943a761a587a396a38193a9839873a27382735273a0738073a6539143904363525371a34132a0a94043a7a67587a35273a07375a182a1a471a051a341
private theorem box27686_28_gram2094_checked : box27686_28_gram2094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2092_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2094_run (by decide +kernel)

def box27686_28_gram2092 : Tree 12 := .split 25 0x81939873974087a3879321739043a3415031403132709840974084a787a384938073914390436372a3715371437170313270 1 10 (135870877542342) box27686_28_gram2093 box27686_28_gram2094
private theorem box27686_28_gram2092_checked : box27686_28_gram2092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2091_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2092_run box27686_28_gram2092_left_eq box27686_28_gram2092_right_eq box27686_28_gram2093_checked box27686_28_gram2094_checked

private def box27686_28_gram2095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2091_right.bind (run row27686Orientation.signs 20 0x81939873637297402173503140313270984084a787a38493807391439043a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram2095_run0 : Option (Grid 12) := box27686_28_gram2095_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2095_run0_eq : (box27686_28_gram2091_right.bind (run row27686Orientation.signs 20 0x81939873637297402173503140313270984084a787a38493807391439043a3716371537143717031)) = box27686_28_gram2095_run0 := by decide +kernel

private theorem box27686_28_gram2095_run : box27686_28_gram2091_right.bind (run row27686Orientation.signs 20 0x81939873637297402173503140313270984084a787a38493807391439043a3716371537143717031) = box27686_28_gram2095_run0 :=
  box27686_28_gram2095_run0_eq

private def box27686_28_gram2095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2095_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2095_left : Option (Grid 12) := box27686_28_gram2095_leftRows.map Grid.ofRows
private theorem box27686_28_gram2095_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2095_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2095_left := by decide +kernel

private def box27686_28_gram2095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2095_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2095_right : Option (Grid 12) := box27686_28_gram2095_rightRows.map Grid.ofRows
private theorem box27686_28_gram2095_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2095_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2095_right := by decide +kernel

private def box27686_28_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2095_left.bind (run row27686Orientation.signs 32 0x716561827632826186b963a996b861a598a396a3819382739173635287a1a341a621862132a0a94086b943a761a598a396a38193a9839783a273827352739173a6539043635287a15371a34132a0a940a6758193978398735273765387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2096_run0 : Option (Grid 12) := box27686_28_gram2096_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2096_run0_eq : (box27686_28_gram2095_left.bind (run row27686Orientation.signs 32 0x716561827632826186b963a996b861a598a396a3819382739173635287a1a341a621862132a0a94086b943a761a598a396a38193a9839783a273827352739173a6539043635287a15371a34132a0a940a6758193978398735273765387a175a182a1a471a371a051)) = box27686_28_gram2096_run0 := by decide +kernel

private def box27686_28_gram2096_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2096_run0.bind (run row27686Orientation.signs 20 0x716561827632826186b963a996b861a598a396a3819382739173635287a1a341a621862132a0a940))).map Grid.toRows)
private def box27686_28_gram2096_run32 : Option (Grid 12) := box27686_28_gram2096_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2096_run32_eq : (box27686_28_gram2096_run0.bind (run row27686Orientation.signs 20 0x716561827632826186b963a996b861a598a396a3819382739173635287a1a341a621862132a0a940)) = box27686_28_gram2096_run32 := by decide +kernel

private theorem box27686_28_gram2096_run : box27686_28_gram2095_left.bind (run row27686Orientation.signs 52 0x716561827632826186b963a996b861a598a396a3819382739173635287a1a341a621862132a0a94086b943a761a598a396a38193a9839783a273827352739173a6539043635287a15371a34132a0a940a6758193978398735273765387a175a182a1a471a371a051) = box27686_28_gram2096_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x716561827632826186b963a996b861a598a396a3819382739173635287a1a341a621862132a0a94086b943a761a598a396a38193a9839783a273827352739173a6539043635287a15371a34132a0a940a6758193978398735273765387a175a182a1a471a371a051 box27686_28_gram2096_run0_eq (box27686_28_gram2096_run32_eq)

def box27686_28_gram2096 : Tree 12 := .close 52 0x716561827632826186b963a996b861a598a396a3819382739173635287a1a341a621862132a0a94086b943a761a598a396a38193a9839783a273827352739173a6539043635287a15371a34132a0a940a6758193978398735273765387a175a182a1a471a371a051
private theorem box27686_28_gram2096_checked : box27686_28_gram2096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2095_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2096_run (by decide +kernel)

private def box27686_28_gram2097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2095_right.bind (run row27686Orientation.signs 32 0x409898b696759783957140318621762184a021a0974086b996b843a761a587a396a397839873a2738273807391436352a0518741a34150314031a6218621a940974086b943a761a587a396a382a384938193a9839873a27382735273a073a653765391439043635284715371a341403132a0a94043a7a67587a3527375a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2097_run0 : Option (Grid 12) := box27686_28_gram2097_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2097_run0_eq : (box27686_28_gram2095_right.bind (run row27686Orientation.signs 32 0x409898b696759783957140318621762184a021a0974086b996b843a761a587a396a397839873a2738273807391436352a0518741a34150314031a6218621a940974086b943a761a587a396a382a384938193a9839873a27382735273a073a653765391439043635284715371a341403132a0a94043a7a67587a3527375a182a1a471a371a051)) = box27686_28_gram2097_run0 := by decide +kernel

private def box27686_28_gram2097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2097_run0.bind (run row27686Orientation.signs 32 0x409898b696759783957140318621762184a021a0974086b996b843a761a587a396a397839873a2738273807391436352a0518741a34150314031a6218621a940974086b943a7))).map Grid.toRows)
private def box27686_28_gram2097_run32 : Option (Grid 12) := box27686_28_gram2097_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2097_run32_eq : (box27686_28_gram2097_run0.bind (run row27686Orientation.signs 32 0x409898b696759783957140318621762184a021a0974086b996b843a761a587a396a397839873a2738273807391436352a0518741a34150314031a6218621a940974086b943a7)) = box27686_28_gram2097_run32 := by decide +kernel

private def box27686_28_gram2097_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2097_run32.bind (run row27686Orientation.signs 3 0x409898b69675))).map Grid.toRows)
private def box27686_28_gram2097_run64 : Option (Grid 12) := box27686_28_gram2097_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2097_run64_eq : (box27686_28_gram2097_run32.bind (run row27686Orientation.signs 3 0x409898b69675)) = box27686_28_gram2097_run64 := by decide +kernel

private theorem box27686_28_gram2097_run : box27686_28_gram2095_right.bind (run row27686Orientation.signs 67 0x409898b696759783957140318621762184a021a0974086b996b843a761a587a396a397839873a2738273807391436352a0518741a34150314031a6218621a940974086b943a761a587a396a382a384938193a9839873a27382735273a073a653765391439043635284715371a341403132a0a94043a7a67587a3527375a182a1a471a371a051) = box27686_28_gram2097_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x409898b696759783957140318621762184a021a0974086b996b843a761a587a396a397839873a2738273807391436352a0518741a34150314031a6218621a940974086b943a761a587a396a382a384938193a9839873a27382735273a073a653765391439043635284715371a341403132a0a94043a7a67587a3527375a182a1a471a371a051 box27686_28_gram2097_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x409898b696759783957140318621762184a021a0974086b996b843a761a587a396a397839873a2738273807391436352a0518741a34150314031a6218621a940974086b943a7 box27686_28_gram2097_run32_eq (box27686_28_gram2097_run64_eq))

def box27686_28_gram2097 : Tree 12 := .close 67 0x409898b696759783957140318621762184a021a0974086b996b843a761a587a396a397839873a2738273807391436352a0518741a34150314031a6218621a940974086b943a761a587a396a382a384938193a9839873a27382735273a073a653765391439043635284715371a341403132a0a94043a7a67587a3527375a182a1a471a371a051
private theorem box27686_28_gram2097_checked : box27686_28_gram2097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2095_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2097_run (by decide +kernel)

def box27686_28_gram2095 : Tree 12 := .split 20 0x81939873637297402173503140313270984084a787a38493807391439043a3716371537143717031 1 10 (135870877542342) box27686_28_gram2096 box27686_28_gram2097
private theorem box27686_28_gram2095_checked : box27686_28_gram2095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2091_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2095_run box27686_28_gram2095_left_eq box27686_28_gram2095_right_eq box27686_28_gram2096_checked box27686_28_gram2097_checked

def box27686_28_gram2091 : Tree 12 := .split 15 0x4031984084a787a380739753954375a1a4715471a3716371537143717031 3 7 (62122013767611) box27686_28_gram2092 box27686_28_gram2095
private theorem box27686_28_gram2091_checked : box27686_28_gram2091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2085_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2091_run box27686_28_gram2091_left_eq box27686_28_gram2091_right_eq box27686_28_gram2092_checked box27686_28_gram2095_checked

def box27686_28_gram2085 : Tree 12 := .split 1 0x75a1 1 7 (-84321838097613) box27686_28_gram2086 box27686_28_gram2091
private theorem box27686_28_gram2085_checked : box27686_28_gram2085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2079_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2085_run box27686_28_gram2085_left_eq box27686_28_gram2085_right_eq box27686_28_gram2086_checked box27686_28_gram2091_checked

def box27686_28_gram2079 : Tree 12 := .split 6 0x923040313270507343717031 1 10 (130234429369519) box27686_28_gram2080 box27686_28_gram2085
theorem box27686_28_gram2079_checked : box27686_28_gram2079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2063_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2079_run box27686_28_gram2079_left_eq box27686_28_gram2079_right_eq box27686_28_gram2080_checked box27686_28_gram2085_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
