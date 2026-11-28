module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1853_right.bind (run row27686Orientation.signs 6 0x923040313270507343717031))).map Grid.toRows)
private def box27686_26_gram1865_run0 : Option (Grid 12) := box27686_26_gram1865_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1865_run0_eq : (box27686_26_gram1853_right.bind (run row27686Orientation.signs 6 0x923040313270507343717031)) = box27686_26_gram1865_run0 := by decide +kernel

private theorem box27686_26_gram1865_run : box27686_26_gram1853_right.bind (run row27686Orientation.signs 6 0x923040313270507343717031) = box27686_26_gram1865_run0 :=
  box27686_26_gram1865_run0_eq

private def box27686_26_gram1865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1865_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram1865_left : Option (Grid 12) := box27686_26_gram1865_leftRows.map Grid.ofRows
private theorem box27686_26_gram1865_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1865_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1865_left := by decide +kernel

private def box27686_26_gram1865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1865_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram1865_right : Option (Grid 12) := box27686_26_gram1865_rightRows.map Grid.ofRows
private theorem box27686_26_gram1865_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1865_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1865_right := by decide +kernel

private def box27686_26_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1865_left.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_26_gram1866_run0 : Option (Grid 12) := box27686_26_gram1866_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1866_run0_eq : (box27686_26_gram1865_left.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_26_gram1866_run0 := by decide +kernel

private theorem box27686_26_gram1866_run : box27686_26_gram1865_left.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_26_gram1866_run0 :=
  box27686_26_gram1866_run0_eq

private def box27686_26_gram1866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1866_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1866_left : Option (Grid 12) := box27686_26_gram1866_leftRows.map Grid.ofRows
private theorem box27686_26_gram1866_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1866_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1866_left := by decide +kernel

private def box27686_26_gram1866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1866_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1866_right : Option (Grid 12) := box27686_26_gram1866_rightRows.map Grid.ofRows
private theorem box27686_26_gram1866_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1866_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1866_right := by decide +kernel

private def box27686_26_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1866_left.bind (run row27686Orientation.signs 32 0x41a884a781a7a48771949783917387a1874184a081939783987391738073917497a387a38493a983a34198a0a9409840974084a787a380a38493a0739753954354a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram1867_run0 : Option (Grid 12) := box27686_26_gram1867_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1867_run0_eq : (box27686_26_gram1866_left.bind (run row27686Orientation.signs 32 0x41a884a781a7a48771949783917387a1874184a081939783987391738073917497a387a38493a983a34198a0a9409840974084a787a380a38493a0739753954354a1a471a371537143717031)) = box27686_26_gram1867_run0 := by decide +kernel

private def box27686_26_gram1867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1867_run0.bind (run row27686Orientation.signs 6 0x41a884a781a7a48771949783))).map Grid.toRows)
private def box27686_26_gram1867_run32 : Option (Grid 12) := box27686_26_gram1867_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1867_run32_eq : (box27686_26_gram1867_run0.bind (run row27686Orientation.signs 6 0x41a884a781a7a48771949783)) = box27686_26_gram1867_run32 := by decide +kernel

private theorem box27686_26_gram1867_run : box27686_26_gram1866_left.bind (run row27686Orientation.signs 38 0x41a884a781a7a48771949783917387a1874184a081939783987391738073917497a387a38493a983a34198a0a9409840974084a787a380a38493a0739753954354a1a471a371537143717031) = box27686_26_gram1867_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x41a884a781a7a48771949783917387a1874184a081939783987391738073917497a387a38493a983a34198a0a9409840974084a787a380a38493a0739753954354a1a471a371537143717031 box27686_26_gram1867_run0_eq (box27686_26_gram1867_run32_eq)

def box27686_26_gram1867 : Tree 12 := .close 38 0x41a884a781a7a48771949783917387a1874184a081939783987391738073917497a387a38493a983a34198a0a9409840974084a787a380a38493a0739753954354a1a471a371537143717031
private theorem box27686_26_gram1867_checked : box27686_26_gram1867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1866_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1867_run (by decide +kernel)

private def box27686_26_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1866_right.bind (run row27686Orientation.signs 32 0x97b5b795b785b56287a185a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a1b7819731903184909174b793b193819397839173807387a18741903198409174819397839173807387a184a1917481939783917387a18471b398917498a381939783917387a184938193a9839783987398a09740914097a387a352732173a07380735371a34140313270a94087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1868_run0 : Option (Grid 12) := box27686_26_gram1868_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1868_run0_eq : (box27686_26_gram1866_right.bind (run row27686Orientation.signs 32 0x97b5b795b785b56287a185a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a1b7819731903184909174b793b193819397839173807387a18741903198409174819397839173807387a184a1917481939783917387a18471b398917498a381939783917387a184938193a9839783987398a09740914097a387a352732173a07380735371a34140313270a94087a3914375a1a471a37143717031)) = box27686_26_gram1868_run0 := by decide +kernel

private def box27686_26_gram1868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1868_run0.bind (run row27686Orientation.signs 32 0x97b5b795b785b56287a185a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a1b7819731903184909174b793b193819397839173807387a18741903198409174819397839173807387a184a1917481939783917387a18471b398))).map Grid.toRows)
private def box27686_26_gram1868_run32 : Option (Grid 12) := box27686_26_gram1868_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1868_run32_eq : (box27686_26_gram1868_run0.bind (run row27686Orientation.signs 32 0x97b5b795b785b56287a185a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a1b7819731903184909174b793b193819397839173807387a18741903198409174819397839173807387a184a1917481939783917387a18471b398)) = box27686_26_gram1868_run32 := by decide +kernel

private def box27686_26_gram1868_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1868_run32.bind (run row27686Orientation.signs 24 0x97b5b795b785b56287a185a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173))).map Grid.toRows)
private def box27686_26_gram1868_run64 : Option (Grid 12) := box27686_26_gram1868_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1868_run64_eq : (box27686_26_gram1868_run32.bind (run row27686Orientation.signs 24 0x97b5b795b785b56287a185a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173)) = box27686_26_gram1868_run64 := by decide +kernel

private theorem box27686_26_gram1868_run : box27686_26_gram1866_right.bind (run row27686Orientation.signs 88 0x97b5b795b785b56287a185a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a1b7819731903184909174b793b193819397839173807387a18741903198409174819397839173807387a184a1917481939783917387a18471b398917498a381939783917387a184938193a9839783987398a09740914097a387a352732173a07380735371a34140313270a94087a3914375a1a471a37143717031) = box27686_26_gram1868_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x97b5b795b785b56287a185a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a1b7819731903184909174b793b193819397839173807387a18741903198409174819397839173807387a184a1917481939783917387a18471b398917498a381939783917387a184938193a9839783987398a09740914097a387a352732173a07380735371a34140313270a94087a3914375a1a471a37143717031 box27686_26_gram1868_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x97b5b795b785b56287a185a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a1b7819731903184909174b793b193819397839173807387a18741903198409174819397839173807387a184a1917481939783917387a18471b398 box27686_26_gram1868_run32_eq (box27686_26_gram1868_run64_eq))

def box27686_26_gram1868 : Tree 12 := .close 88 0x97b5b795b785b56287a185a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a1b7819731903184909174b793b193819397839173807387a18741903198409174819397839173807387a184a1917481939783917387a18471b398917498a381939783917387a184938193a9839783987398a09740914097a387a352732173a07380735371a34140313270a94087a3914375a1a471a37143717031
private theorem box27686_26_gram1868_checked : box27686_26_gram1868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1866_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1868_run (by decide +kernel)

def box27686_26_gram1866 : Tree 12 := .split 2 0xa051a941 1 7 (-84002507784966) box27686_26_gram1867 box27686_26_gram1868
private theorem box27686_26_gram1866_checked : box27686_26_gram1866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1865_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1866_run box27686_26_gram1866_left_eq box27686_26_gram1866_right_eq box27686_26_gram1867_checked box27686_26_gram1868_checked

private def box27686_26_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1865_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_26_gram1869_run0 : Option (Grid 12) := box27686_26_gram1869_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1869_run0_eq : (box27686_26_gram1865_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_26_gram1869_run0 := by decide +kernel

private theorem box27686_26_gram1869_run : box27686_26_gram1865_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_26_gram1869_run0 :=
  box27686_26_gram1869_run0_eq

private def box27686_26_gram1869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1869_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1869_left : Option (Grid 12) := box27686_26_gram1869_leftRows.map Grid.ofRows
private theorem box27686_26_gram1869_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1869_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1869_left := by decide +kernel

private def box27686_26_gram1869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1869_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1869_right : Option (Grid 12) := box27686_26_gram1869_rightRows.map Grid.ofRows
private theorem box27686_26_gram1869_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1869_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1869_right := by decide +kernel

private def box27686_26_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1869_left.bind (run row27686Orientation.signs 16 0x9840974084a787a380a3a051a34150314031975375a1a4715371437132717031))).map Grid.toRows)
private def box27686_26_gram1870_run0 : Option (Grid 12) := box27686_26_gram1870_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1870_run0_eq : (box27686_26_gram1869_left.bind (run row27686Orientation.signs 16 0x9840974084a787a380a3a051a34150314031975375a1a4715371437132717031)) = box27686_26_gram1870_run0 := by decide +kernel

private theorem box27686_26_gram1870_run : box27686_26_gram1869_left.bind (run row27686Orientation.signs 16 0x9840974084a787a380a3a051a34150314031975375a1a4715371437132717031) = box27686_26_gram1870_run0 :=
  box27686_26_gram1870_run0_eq

private def box27686_26_gram1870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1870_run0 0 0 3 7 (61378247929926) false).map Grid.toRows)
private def box27686_26_gram1870_left : Option (Grid 12) := box27686_26_gram1870_leftRows.map Grid.ofRows
private theorem box27686_26_gram1870_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1870_run0 0 0 3 7 (61378247929926) false = box27686_26_gram1870_left := by decide +kernel

private def box27686_26_gram1870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1870_run0 0 0 3 7 (61378247929926) true).map Grid.toRows)
private def box27686_26_gram1870_right : Option (Grid 12) := box27686_26_gram1870_rightRows.map Grid.ofRows
private theorem box27686_26_gram1870_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1870_run0 0 0 3 7 (61378247929926) true = box27686_26_gram1870_right := by decide +kernel

private def box27686_26_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1870_left.bind (run row27686Orientation.signs 32 0x21b661a5b273b753a653b792b5626352b781b2818271874192a0b19852b6b26598a392a38193b573a2739173b781b281a940b398b198b1849174b793879381939783b18398738273917390739740b39884a798a397a387a390a3a98352732173a0738741a341403184a03270a940849381939873a07390738073914363725371437170313270))).map Grid.toRows)
private def box27686_26_gram1871_run0 : Option (Grid 12) := box27686_26_gram1871_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1871_run0_eq : (box27686_26_gram1870_left.bind (run row27686Orientation.signs 32 0x21b661a5b273b753a653b792b5626352b781b2818271874192a0b19852b6b26598a392a38193b573a2739173b781b281a940b398b198b1849174b793879381939783b18398738273917390739740b39884a798a397a387a390a3a98352732173a0738741a341403184a03270a940849381939873a07390738073914363725371437170313270)) = box27686_26_gram1871_run0 := by decide +kernel

private def box27686_26_gram1871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1871_run0.bind (run row27686Orientation.signs 32 0x21b661a5b273b753a653b792b5626352b781b2818271874192a0b19852b6b26598a392a38193b573a2739173b781b281a940b398b198b1849174b793879381939783b1839873))).map Grid.toRows)
private def box27686_26_gram1871_run32 : Option (Grid 12) := box27686_26_gram1871_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1871_run32_eq : (box27686_26_gram1871_run0.bind (run row27686Orientation.signs 32 0x21b661a5b273b753a653b792b5626352b781b2818271874192a0b19852b6b26598a392a38193b573a2739173b781b281a940b398b198b1849174b793879381939783b1839873)) = box27686_26_gram1871_run32 := by decide +kernel

private def box27686_26_gram1871_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1871_run32.bind (run row27686Orientation.signs 3 0x21b661a5b273))).map Grid.toRows)
private def box27686_26_gram1871_run64 : Option (Grid 12) := box27686_26_gram1871_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1871_run64_eq : (box27686_26_gram1871_run32.bind (run row27686Orientation.signs 3 0x21b661a5b273)) = box27686_26_gram1871_run64 := by decide +kernel

private theorem box27686_26_gram1871_run : box27686_26_gram1870_left.bind (run row27686Orientation.signs 67 0x21b661a5b273b753a653b792b5626352b781b2818271874192a0b19852b6b26598a392a38193b573a2739173b781b281a940b398b198b1849174b793879381939783b18398738273917390739740b39884a798a397a387a390a3a98352732173a0738741a341403184a03270a940849381939873a07390738073914363725371437170313270) = box27686_26_gram1871_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x21b661a5b273b753a653b792b5626352b781b2818271874192a0b19852b6b26598a392a38193b573a2739173b781b281a940b398b198b1849174b793879381939783b18398738273917390739740b39884a798a397a387a390a3a98352732173a0738741a341403184a03270a940849381939873a07390738073914363725371437170313270 box27686_26_gram1871_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x21b661a5b273b753a653b792b5626352b781b2818271874192a0b19852b6b26598a392a38193b573a2739173b781b281a940b398b198b1849174b793879381939783b1839873 box27686_26_gram1871_run32_eq (box27686_26_gram1871_run64_eq))

def box27686_26_gram1871 : Tree 12 := .close 67 0x21b661a5b273b753a653b792b5626352b781b2818271874192a0b19852b6b26598a392a38193b573a2739173b781b281a940b398b198b1849174b793879381939783b18398738273917390739740b39884a798a397a387a390a3a98352732173a0738741a341403184a03270a940849381939873a07390738073914363725371437170313270
private theorem box27686_26_gram1871_checked : box27686_26_gram1871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1870_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1871_run (by decide +kernel)

private def box27686_26_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1870_right.bind (run row27686Orientation.signs 32 0x9765978396739573763263a996b8a62186219840974086b996b861a596a3a621862184a082a0a940984086b961a596a390738073a653635287a1874184a0a940984097408193a9839783a2738273527391732173a0739073807363728741a341403184a032709740a67587a384938193978398738073765391436371537143713271705175317031))).map Grid.toRows)
private def box27686_26_gram1872_run0 : Option (Grid 12) := box27686_26_gram1872_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1872_run0_eq : (box27686_26_gram1870_right.bind (run row27686Orientation.signs 32 0x9765978396739573763263a996b8a62186219840974086b996b861a596a3a621862184a082a0a940984086b961a596a390738073a653635287a1874184a0a940984097408193a9839783a2738273527391732173a0739073807363728741a341403184a032709740a67587a384938193978398738073765391436371537143713271705175317031)) = box27686_26_gram1872_run0 := by decide +kernel

private def box27686_26_gram1872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1872_run0.bind (run row27686Orientation.signs 32 0x9765978396739573763263a996b8a62186219840974086b996b861a596a3a621862184a082a0a940984086b961a596a390738073a653635287a1874184a0a940984097408193a983))).map Grid.toRows)
private def box27686_26_gram1872_run32 : Option (Grid 12) := box27686_26_gram1872_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1872_run32_eq : (box27686_26_gram1872_run0.bind (run row27686Orientation.signs 32 0x9765978396739573763263a996b8a62186219840974086b996b861a596a3a621862184a082a0a940984086b961a596a390738073a653635287a1874184a0a940984097408193a983)) = box27686_26_gram1872_run32 := by decide +kernel

private def box27686_26_gram1872_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1872_run32.bind (run row27686Orientation.signs 4 0x9765978396739573))).map Grid.toRows)
private def box27686_26_gram1872_run64 : Option (Grid 12) := box27686_26_gram1872_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1872_run64_eq : (box27686_26_gram1872_run32.bind (run row27686Orientation.signs 4 0x9765978396739573)) = box27686_26_gram1872_run64 := by decide +kernel

private theorem box27686_26_gram1872_run : box27686_26_gram1870_right.bind (run row27686Orientation.signs 68 0x9765978396739573763263a996b8a62186219840974086b996b861a596a3a621862184a082a0a940984086b961a596a390738073a653635287a1874184a0a940984097408193a9839783a2738273527391732173a0739073807363728741a341403184a032709740a67587a384938193978398738073765391436371537143713271705175317031) = box27686_26_gram1872_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x9765978396739573763263a996b8a62186219840974086b996b861a596a3a621862184a082a0a940984086b961a596a390738073a653635287a1874184a0a940984097408193a9839783a2738273527391732173a0739073807363728741a341403184a032709740a67587a384938193978398738073765391436371537143713271705175317031 box27686_26_gram1872_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x9765978396739573763263a996b8a62186219840974086b996b861a596a3a621862184a082a0a940984086b961a596a390738073a653635287a1874184a0a940984097408193a983 box27686_26_gram1872_run32_eq (box27686_26_gram1872_run64_eq))

def box27686_26_gram1872 : Tree 12 := .close 68 0x9765978396739573763263a996b8a62186219840974086b996b861a596a3a621862184a082a0a940984086b961a596a390738073a653635287a1874184a0a940984097408193a9839783a2738273527391732173a0739073807363728741a341403184a032709740a67587a384938193978398738073765391436371537143713271705175317031
private theorem box27686_26_gram1872_checked : box27686_26_gram1872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1870_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1872_run (by decide +kernel)

def box27686_26_gram1870 : Tree 12 := .split 16 0x9840974084a787a380a3a051a34150314031975375a1a4715371437132717031 3 7 (61378247929926) box27686_26_gram1871 box27686_26_gram1872
private theorem box27686_26_gram1870_checked : box27686_26_gram1870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1869_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1870_run box27686_26_gram1870_left_eq box27686_26_gram1870_right_eq box27686_26_gram1871_checked box27686_26_gram1872_checked

private def box27686_26_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1869_right.bind (run row27686Orientation.signs 20 0x807384a787a38493a341984084a787a380a3a0739753954387a175a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram1873_run0 : Option (Grid 12) := box27686_26_gram1873_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1873_run0_eq : (box27686_26_gram1869_right.bind (run row27686Orientation.signs 20 0x807384a787a38493a341984084a787a380a3a0739753954387a175a154a1a471a371537143717031)) = box27686_26_gram1873_run0 := by decide +kernel

private theorem box27686_26_gram1873_run : box27686_26_gram1869_right.bind (run row27686Orientation.signs 20 0x807384a787a38493a341984084a787a380a3a0739753954387a175a154a1a471a371537143717031) = box27686_26_gram1873_run0 :=
  box27686_26_gram1873_run0_eq

private def box27686_26_gram1873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1873_run0 0 0 3 7 (61378247929926) false).map Grid.toRows)
private def box27686_26_gram1873_left : Option (Grid 12) := box27686_26_gram1873_leftRows.map Grid.ofRows
private theorem box27686_26_gram1873_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1873_run0 0 0 3 7 (61378247929926) false = box27686_26_gram1873_left := by decide +kernel

private def box27686_26_gram1873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1873_run0 0 0 3 7 (61378247929926) true).map Grid.toRows)
private def box27686_26_gram1873_right : Option (Grid 12) := box27686_26_gram1873_rightRows.map Grid.ofRows
private theorem box27686_26_gram1873_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1873_run0 0 0 3 7 (61378247929926) true = box27686_26_gram1873_right := by decide +kernel

private def box27686_26_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1873_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a59671a6218621762196b861a5a621862161a5827380738741a62161a58471a62161a5819397839873a653765363529740914087a3a2735273217390436372a3414031327084937653914363725371437170319840))).map Grid.toRows)
private def box27686_26_gram1874_run0 : Option (Grid 12) := box27686_26_gram1874_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1874_run0_eq : (box27686_26_gram1873_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a59671a6218621762196b861a5a621862161a5827380738741a62161a58471a62161a5819397839873a653765363529740914087a3a2735273217390436372a3414031327084937653914363725371437170319840)) = box27686_26_gram1874_run0 := by decide +kernel

private def box27686_26_gram1874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1874_run0.bind (run row27686Orientation.signs 20 0x60828072607276816081826186b996b898b661a59671a6218621762196b861a5a621862161a58273))).map Grid.toRows)
private def box27686_26_gram1874_run32 : Option (Grid 12) := box27686_26_gram1874_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1874_run32_eq : (box27686_26_gram1874_run0.bind (run row27686Orientation.signs 20 0x60828072607276816081826186b996b898b661a59671a6218621762196b861a5a621862161a58273)) = box27686_26_gram1874_run32 := by decide +kernel

private theorem box27686_26_gram1874_run : box27686_26_gram1873_left.bind (run row27686Orientation.signs 52 0x60828072607276816081826186b996b898b661a59671a6218621762196b861a5a621862161a5827380738741a62161a58471a62161a5819397839873a653765363529740914087a3a2735273217390436372a3414031327084937653914363725371437170319840) = box27686_26_gram1874_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x60828072607276816081826186b996b898b661a59671a6218621762196b861a5a621862161a5827380738741a62161a58471a62161a5819397839873a653765363529740914087a3a2735273217390436372a3414031327084937653914363725371437170319840 box27686_26_gram1874_run0_eq (box27686_26_gram1874_run32_eq)

def box27686_26_gram1874 : Tree 12 := .close 52 0x60828072607276816081826186b996b898b661a59671a6218621762196b861a5a621862161a5827380738741a62161a58471a62161a5819397839873a653765363529740914087a3a2735273217390436372a3414031327084937653914363725371437170319840
private theorem box27686_26_gram1874_checked : box27686_26_gram1874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1873_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1874_run (by decide +kernel)

private def box27686_26_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1873_right.bind (run row27686Orientation.signs 25 0x63528193987332a0a94097405273217390436372a05150314031327087a3765391436372a371637153714371703132709840))).map Grid.toRows)
private def box27686_26_gram1875_run0 : Option (Grid 12) := box27686_26_gram1875_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1875_run0_eq : (box27686_26_gram1873_right.bind (run row27686Orientation.signs 25 0x63528193987332a0a94097405273217390436372a05150314031327087a3765391436372a371637153714371703132709840)) = box27686_26_gram1875_run0 := by decide +kernel

private theorem box27686_26_gram1875_run : box27686_26_gram1873_right.bind (run row27686Orientation.signs 25 0x63528193987332a0a94097405273217390436372a05150314031327087a3765391436372a371637153714371703132709840) = box27686_26_gram1875_run0 :=
  box27686_26_gram1875_run0_eq

private def box27686_26_gram1875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1875_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram1875_left : Option (Grid 12) := box27686_26_gram1875_leftRows.map Grid.ofRows
private theorem box27686_26_gram1875_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1875_run0 0 0 1 10 (135206246471571) false = box27686_26_gram1875_left := by decide +kernel

private def box27686_26_gram1875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1875_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram1875_right : Option (Grid 12) := box27686_26_gram1875_rightRows.map Grid.ofRows
private theorem box27686_26_gram1875_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1875_run0 0 0 1 10 (135206246471571) true = box27686_26_gram1875_right := by decide +kernel

private def box27686_26_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1875_left.bind (run row27686Orientation.signs 32 0x98b6967595718621762186b996b861a598a396a3917376926352a341a621862192a0a94061a5a675917492a3a9839783a27382735273a65387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram1876_run0 : Option (Grid 12) := box27686_26_gram1876_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1876_run0_eq : (box27686_26_gram1875_left.bind (run row27686Orientation.signs 32 0x98b6967595718621762186b996b861a598a396a3917376926352a341a621862192a0a94061a5a675917492a3a9839783a27382735273a65387a175a182a1a471a371a051)) = box27686_26_gram1876_run0 := by decide +kernel

private def box27686_26_gram1876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1876_run0.bind (run row27686Orientation.signs 2 0x98b69675))).map Grid.toRows)
private def box27686_26_gram1876_run32 : Option (Grid 12) := box27686_26_gram1876_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1876_run32_eq : (box27686_26_gram1876_run0.bind (run row27686Orientation.signs 2 0x98b69675)) = box27686_26_gram1876_run32 := by decide +kernel

private theorem box27686_26_gram1876_run : box27686_26_gram1875_left.bind (run row27686Orientation.signs 34 0x98b6967595718621762186b996b861a598a396a3917376926352a341a621862192a0a94061a5a675917492a3a9839783a27382735273a65387a175a182a1a471a371a051) = box27686_26_gram1876_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b6967595718621762186b996b861a598a396a3917376926352a341a621862192a0a94061a5a675917492a3a9839783a27382735273a65387a175a182a1a471a371a051 box27686_26_gram1876_run0_eq (box27686_26_gram1876_run32_eq)

def box27686_26_gram1876 : Tree 12 := .close 34 0x98b6967595718621762186b996b861a598a396a3917376926352a341a621862192a0a94061a5a675917492a3a9839783a27382735273a65387a175a182a1a471a371a051
private theorem box27686_26_gram1876_checked : box27686_26_gram1876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1875_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1876_run (by decide +kernel)

private def box27686_26_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1875_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a3a34186217621a940974086b943a761a598a396a38193a983978398738273a6537653954391439043635295715371a3414031a94043a7a67587a35273a07375a154a182a1a471a051a341))).map Grid.toRows)
private def box27686_26_gram1877_run0 : Option (Grid 12) := box27686_26_gram1877_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1877_run0_eq : (box27686_26_gram1875_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a3a34186217621a940974086b943a761a598a396a38193a983978398738273a6537653954391439043635295715371a3414031a94043a7a67587a35273a07375a154a182a1a471a051a341)) = box27686_26_gram1877_run0 := by decide +kernel

private def box27686_26_gram1877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1877_run0.bind (run row27686Orientation.signs 10 0x86b996b898b6967598a3a34186217621a9409740))).map Grid.toRows)
private def box27686_26_gram1877_run32 : Option (Grid 12) := box27686_26_gram1877_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1877_run32_eq : (box27686_26_gram1877_run0.bind (run row27686Orientation.signs 10 0x86b996b898b6967598a3a34186217621a9409740)) = box27686_26_gram1877_run32 := by decide +kernel

private theorem box27686_26_gram1877_run : box27686_26_gram1875_right.bind (run row27686Orientation.signs 42 0x86b996b898b6967598a3a34186217621a940974086b943a761a598a396a38193a983978398738273a6537653954391439043635295715371a3414031a94043a7a67587a35273a07375a154a182a1a471a051a341) = box27686_26_gram1877_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b6967598a3a34186217621a940974086b943a761a598a396a38193a983978398738273a6537653954391439043635295715371a3414031a94043a7a67587a35273a07375a154a182a1a471a051a341 box27686_26_gram1877_run0_eq (box27686_26_gram1877_run32_eq)

def box27686_26_gram1877 : Tree 12 := .close 42 0x86b996b898b6967598a3a34186217621a940974086b943a761a598a396a38193a983978398738273a6537653954391439043635295715371a3414031a94043a7a67587a35273a07375a154a182a1a471a051a341
private theorem box27686_26_gram1877_checked : box27686_26_gram1877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1875_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1877_run (by decide +kernel)

def box27686_26_gram1875 : Tree 12 := .split 25 0x63528193987332a0a94097405273217390436372a05150314031327087a3765391436372a371637153714371703132709840 1 10 (135206246471571) box27686_26_gram1876 box27686_26_gram1877
private theorem box27686_26_gram1875_checked : box27686_26_gram1875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1873_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1875_run box27686_26_gram1875_left_eq box27686_26_gram1875_right_eq box27686_26_gram1876_checked box27686_26_gram1877_checked

def box27686_26_gram1873 : Tree 12 := .split 20 0x807384a787a38493a341984084a787a380a3a0739753954387a175a154a1a471a371537143717031 3 7 (61378247929926) box27686_26_gram1874 box27686_26_gram1875
private theorem box27686_26_gram1873_checked : box27686_26_gram1873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1869_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1873_run box27686_26_gram1873_left_eq box27686_26_gram1873_right_eq box27686_26_gram1874_checked box27686_26_gram1875_checked

def box27686_26_gram1869 : Tree 12 := .split 1 0x75a1 1 7 (-84002507784966) box27686_26_gram1870 box27686_26_gram1873
private theorem box27686_26_gram1869_checked : box27686_26_gram1869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1865_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1869_run box27686_26_gram1869_left_eq box27686_26_gram1869_right_eq box27686_26_gram1870_checked box27686_26_gram1873_checked

def box27686_26_gram1865 : Tree 12 := .split 6 0x923040313270507343717031 1 10 (129547090978453) box27686_26_gram1866 box27686_26_gram1869
theorem box27686_26_gram1865_checked : box27686_26_gram1865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1853_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1865_run box27686_26_gram1865_left_eq box27686_26_gram1865_right_eq box27686_26_gram1866_checked box27686_26_gram1869_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
