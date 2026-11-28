module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1941_left.bind (run row27686Orientation.signs 6 0x923040313270507343717031))).map Grid.toRows)
private def box27686_27_gram1942_run0 : Option (Grid 12) := box27686_27_gram1942_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1942_run0_eq : (box27686_27_gram1941_left.bind (run row27686Orientation.signs 6 0x923040313270507343717031)) = box27686_27_gram1942_run0 := by decide +kernel

private theorem box27686_27_gram1942_run : box27686_27_gram1941_left.bind (run row27686Orientation.signs 6 0x923040313270507343717031) = box27686_27_gram1942_run0 :=
  box27686_27_gram1942_run0_eq

private def box27686_27_gram1942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1942_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram1942_left : Option (Grid 12) := box27686_27_gram1942_leftRows.map Grid.ofRows
private theorem box27686_27_gram1942_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1942_run0 0 0 1 10 (129890654105473) false = box27686_27_gram1942_left := by decide +kernel

private def box27686_27_gram1942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1942_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram1942_right : Option (Grid 12) := box27686_27_gram1942_rightRows.map Grid.ofRows
private theorem box27686_27_gram1942_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1942_run0 0 0 1 10 (129890654105473) true = box27686_27_gram1942_right := by decide +kernel

private def box27686_27_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1942_left.bind (run row27686Orientation.signs 2 0x75a1a051))).map Grid.toRows)
private def box27686_27_gram1943_run0 : Option (Grid 12) := box27686_27_gram1943_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1943_run0_eq : (box27686_27_gram1942_left.bind (run row27686Orientation.signs 2 0x75a1a051)) = box27686_27_gram1943_run0 := by decide +kernel

private theorem box27686_27_gram1943_run : box27686_27_gram1942_left.bind (run row27686Orientation.signs 2 0x75a1a051) = box27686_27_gram1943_run0 :=
  box27686_27_gram1943_run0_eq

private def box27686_27_gram1943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1943_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1943_left : Option (Grid 12) := box27686_27_gram1943_leftRows.map Grid.ofRows
private theorem box27686_27_gram1943_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1943_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1943_left := by decide +kernel

private def box27686_27_gram1943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1943_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1943_right : Option (Grid 12) := box27686_27_gram1943_rightRows.map Grid.ofRows
private theorem box27686_27_gram1943_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1943_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1943_right := by decide +kernel

private def box27686_27_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1943_left.bind (run row27686Orientation.signs 32 0x93a8a387a983987387a187419731a940a0849174849381939783987391738073984384719740917497a387a38493a983a34198a0a940984084a787a380a38493a983a0739853954354a1a471a371537143717031))).map Grid.toRows)
private def box27686_27_gram1944_run0 : Option (Grid 12) := box27686_27_gram1944_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1944_run0_eq : (box27686_27_gram1943_left.bind (run row27686Orientation.signs 32 0x93a8a387a983987387a187419731a940a0849174849381939783987391738073984384719740917497a387a38493a983a34198a0a940984084a787a380a38493a983a0739853954354a1a471a371537143717031)) = box27686_27_gram1944_run0 := by decide +kernel

private def box27686_27_gram1944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1944_run0.bind (run row27686Orientation.signs 10 0x93a8a387a983987387a187419731a940a0849174))).map Grid.toRows)
private def box27686_27_gram1944_run32 : Option (Grid 12) := box27686_27_gram1944_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1944_run32_eq : (box27686_27_gram1944_run0.bind (run row27686Orientation.signs 10 0x93a8a387a983987387a187419731a940a0849174)) = box27686_27_gram1944_run32 := by decide +kernel

private theorem box27686_27_gram1944_run : box27686_27_gram1943_left.bind (run row27686Orientation.signs 42 0x93a8a387a983987387a187419731a940a0849174849381939783987391738073984384719740917497a387a38493a983a34198a0a940984084a787a380a38493a983a0739853954354a1a471a371537143717031) = box27686_27_gram1944_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x93a8a387a983987387a187419731a940a0849174849381939783987391738073984384719740917497a387a38493a983a34198a0a940984084a787a380a38493a983a0739853954354a1a471a371537143717031 box27686_27_gram1944_run0_eq (box27686_27_gram1944_run32_eq)

def box27686_27_gram1944 : Tree 12 := .close 42 0x93a8a387a983987387a187419731a940a0849174849381939783987391738073984384719740917497a387a38493a983a34198a0a940984084a787a380a38493a983a0739853954354a1a471a371537143717031
private theorem box27686_27_gram1944_checked : box27686_27_gram1944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1943_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1944_run (by decide +kernel)

private def box27686_27_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1943_right.bind (run row27686Orientation.signs 32 0xb398b785b265917492a381939783b273917387a185a1b781b571857187419031a9409840b398b198b184917481939783807387a1b7818471874190319840b198b794b1938193917380738471874190319840b39891749783807387a184a1819391739031984091749783807387a184a18741819391739174978387a184a1819398a38493a9839873a0515031a94098409740914087a3a2735273a073807384715371a34197314031327084a787a3914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1945_run0 : Option (Grid 12) := box27686_27_gram1945_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1945_run0_eq : (box27686_27_gram1943_right.bind (run row27686Orientation.signs 32 0xb398b785b265917492a381939783b273917387a185a1b781b571857187419031a9409840b398b198b184917481939783807387a1b7818471874190319840b198b794b1938193917380738471874190319840b39891749783807387a184a1819391739031984091749783807387a184a18741819391739174978387a184a1819398a38493a9839873a0515031a94098409740914087a3a2735273a073807384715371a34197314031327084a787a3914387a175a1a471a37143717031)) = box27686_27_gram1945_run0 := by decide +kernel

private def box27686_27_gram1945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1945_run0.bind (run row27686Orientation.signs 32 0xb398b785b265917492a381939783b273917387a185a1b781b571857187419031a9409840b398b198b184917481939783807387a1b7818471874190319840b198b794b1938193917380738471874190319840b39891749783807387a184a1819391739031984091749783807387a184a18741819391739174978387a1))).map Grid.toRows)
private def box27686_27_gram1945_run32 : Option (Grid 12) := box27686_27_gram1945_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1945_run32_eq : (box27686_27_gram1945_run0.bind (run row27686Orientation.signs 32 0xb398b785b265917492a381939783b273917387a185a1b781b571857187419031a9409840b398b198b184917481939783807387a1b7818471874190319840b198b794b1938193917380738471874190319840b39891749783807387a184a1819391739031984091749783807387a184a18741819391739174978387a1)) = box27686_27_gram1945_run32 := by decide +kernel

private def box27686_27_gram1945_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1945_run32.bind (run row27686Orientation.signs 30 0xb398b785b265917492a381939783b273917387a185a1b781b571857187419031a9409840b398b198b184917481939783807387a1b781847187419031))).map Grid.toRows)
private def box27686_27_gram1945_run64 : Option (Grid 12) := box27686_27_gram1945_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1945_run64_eq : (box27686_27_gram1945_run32.bind (run row27686Orientation.signs 30 0xb398b785b265917492a381939783b273917387a185a1b781b571857187419031a9409840b398b198b184917481939783807387a1b781847187419031)) = box27686_27_gram1945_run64 := by decide +kernel

private theorem box27686_27_gram1945_run : box27686_27_gram1943_right.bind (run row27686Orientation.signs 94 0xb398b785b265917492a381939783b273917387a185a1b781b571857187419031a9409840b398b198b184917481939783807387a1b7818471874190319840b198b794b1938193917380738471874190319840b39891749783807387a184a1819391739031984091749783807387a184a18741819391739174978387a184a1819398a38493a9839873a0515031a94098409740914087a3a2735273a073807384715371a34197314031327084a787a3914387a175a1a471a37143717031) = box27686_27_gram1945_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0xb398b785b265917492a381939783b273917387a185a1b781b571857187419031a9409840b398b198b184917481939783807387a1b7818471874190319840b198b794b1938193917380738471874190319840b39891749783807387a184a1819391739031984091749783807387a184a18741819391739174978387a184a1819398a38493a9839873a0515031a94098409740914087a3a2735273a073807384715371a34197314031327084a787a3914387a175a1a471a37143717031 box27686_27_gram1945_run0_eq (run_from_eq row27686Orientation.signs 32 30 0xb398b785b265917492a381939783b273917387a185a1b781b571857187419031a9409840b398b198b184917481939783807387a1b7818471874190319840b198b794b1938193917380738471874190319840b39891749783807387a184a1819391739031984091749783807387a184a18741819391739174978387a1 box27686_27_gram1945_run32_eq (box27686_27_gram1945_run64_eq))

private def box27686_27_gram1945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1945_run64 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram1945_left : Option (Grid 12) := box27686_27_gram1945_leftRows.map Grid.ofRows
private theorem box27686_27_gram1945_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1945_run64 0 0 3 7 (49972887551607) false = box27686_27_gram1945_left := by decide +kernel

private def box27686_27_gram1945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1945_run64 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram1945_right : Option (Grid 12) := box27686_27_gram1945_rightRows.map Grid.ofRows
private theorem box27686_27_gram1945_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1945_run64 0 0 3 7 (49972887551607) true = box27686_27_gram1945_right := by decide +kernel

private def box27686_27_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1945_left.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b281b5713270b398b19852b6b2657094b18491748493819397839873b573b2738273527391732173b79287a1847153714371974187419031703192a03270a940))).map Grid.toRows)
private def box27686_27_gram1946_run0 : Option (Grid 12) := box27686_27_gram1946_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1946_run0_eq : (box27686_27_gram1945_left.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b281b5713270b398b19852b6b2657094b18491748493819397839873b573b2738273527391732173b79287a1847153714371974187419031703192a03270a940)) = box27686_27_gram1946_run0 := by decide +kernel

private def box27686_27_gram1946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1946_run0.bind (run row27686Orientation.signs 4 0xb25353b2b562b352))).map Grid.toRows)
private def box27686_27_gram1946_run32 : Option (Grid 12) := box27686_27_gram1946_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1946_run32_eq : (box27686_27_gram1946_run0.bind (run row27686Orientation.signs 4 0xb25353b2b562b352)) = box27686_27_gram1946_run32 := by decide +kernel

private theorem box27686_27_gram1946_run : box27686_27_gram1945_left.bind (run row27686Orientation.signs 36 0xb25353b2b562b352b281b5713270b398b19852b6b2657094b18491748493819397839873b573b2738273527391732173b79287a1847153714371974187419031703192a03270a940) = box27686_27_gram1946_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb25353b2b562b352b281b5713270b398b19852b6b2657094b18491748493819397839873b573b2738273527391732173b79287a1847153714371974187419031703192a03270a940 box27686_27_gram1946_run0_eq (box27686_27_gram1946_run32_eq)

def box27686_27_gram1946 : Tree 12 := .close 36 0xb25353b2b562b352b281b5713270b398b19852b6b2657094b18491748493819397839873b573b2738273527391732173b79287a1847153714371974187419031703192a03270a940
private theorem box27686_27_gram1946_checked : box27686_27_gram1946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1945_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1946_run (by decide +kernel)

private def box27686_27_gram1947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1945_right.bind (run row27686Orientation.signs 20 0xb562b281b571b19852b6b2659174819397839873b2738273527391732173b79287a1973192a03270))).map Grid.toRows)
private def box27686_27_gram1947_run0 : Option (Grid 12) := box27686_27_gram1947_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1947_run0_eq : (box27686_27_gram1945_right.bind (run row27686Orientation.signs 20 0xb562b281b571b19852b6b2659174819397839873b2738273527391732173b79287a1973192a03270)) = box27686_27_gram1947_run0 := by decide +kernel

private theorem box27686_27_gram1947_run : box27686_27_gram1945_right.bind (run row27686Orientation.signs 20 0xb562b281b571b19852b6b2659174819397839873b2738273527391732173b79287a1973192a03270) = box27686_27_gram1947_run0 :=
  box27686_27_gram1947_run0_eq

def box27686_27_gram1947 : Tree 12 := .close 20 0xb562b281b571b19852b6b2659174819397839873b2738273527391732173b79287a1973192a03270
private theorem box27686_27_gram1947_checked : box27686_27_gram1947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1945_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1947_run (by decide +kernel)

def box27686_27_gram1945 : Tree 12 := .split 94 0xb398b785b265917492a381939783b273917387a185a1b781b571857187419031a9409840b398b198b184917481939783807387a1b7818471874190319840b198b794b1938193917380738471874190319840b39891749783807387a184a1819391739031984091749783807387a184a18741819391739174978387a184a1819398a38493a9839873a0515031a94098409740914087a3a2735273a073807384715371a34197314031327084a787a3914387a175a1a471a37143717031 3 7 (49972887551607) box27686_27_gram1946 box27686_27_gram1947
private theorem box27686_27_gram1945_checked : box27686_27_gram1945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1943_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1945_run box27686_27_gram1945_left_eq box27686_27_gram1945_right_eq box27686_27_gram1946_checked box27686_27_gram1947_checked

def box27686_27_gram1943 : Tree 12 := .split 2 0x75a1a051 1 7 (-84162388267941) box27686_27_gram1944 box27686_27_gram1945
private theorem box27686_27_gram1943_checked : box27686_27_gram1943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1942_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1943_run box27686_27_gram1943_left_eq box27686_27_gram1943_right_eq box27686_27_gram1944_checked box27686_27_gram1945_checked

private theorem box27686_27_gram1948_run : box27686_27_gram1942_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1942_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1942_right

private def box27686_27_gram1948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1942_right 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1948_left : Option (Grid 12) := box27686_27_gram1948_leftRows.map Grid.ofRows
private theorem box27686_27_gram1948_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1942_right 0 0 1 7 (-84162388267941) false = box27686_27_gram1948_left := by decide +kernel

private def box27686_27_gram1948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1942_right 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1948_right : Option (Grid 12) := box27686_27_gram1948_rightRows.map Grid.ofRows
private theorem box27686_27_gram1948_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1942_right 0 0 1 7 (-84162388267941) true = box27686_27_gram1948_right := by decide +kernel

private def box27686_27_gram1949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1948_left.bind (run row27686Orientation.signs 21 0xb39898a390a3a98397839873a9409840974084a787a380a3a073a051a341403175a1a471437197317031))).map Grid.toRows)
private def box27686_27_gram1949_run0 : Option (Grid 12) := box27686_27_gram1949_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1949_run0_eq : (box27686_27_gram1948_left.bind (run row27686Orientation.signs 21 0xb39898a390a3a98397839873a9409840974084a787a380a3a073a051a341403175a1a471437197317031)) = box27686_27_gram1949_run0 := by decide +kernel

private theorem box27686_27_gram1949_run : box27686_27_gram1948_left.bind (run row27686Orientation.signs 21 0xb39898a390a3a98397839873a9409840974084a787a380a3a073a051a341403175a1a471437197317031) = box27686_27_gram1949_run0 :=
  box27686_27_gram1949_run0_eq

private def box27686_27_gram1949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1949_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram1949_left : Option (Grid 12) := box27686_27_gram1949_leftRows.map Grid.ofRows
private theorem box27686_27_gram1949_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1949_run0 0 0 3 7 (49972887551607) false = box27686_27_gram1949_left := by decide +kernel

private def box27686_27_gram1949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1949_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram1949_right : Option (Grid 12) := box27686_27_gram1949_rightRows.map Grid.ofRows
private theorem box27686_27_gram1949_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1949_run0 0 0 3 7 (49972887551607) true = box27686_27_gram1949_right := by decide +kernel

private def box27686_27_gram1950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1949_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b1849174b2a3819397839873b573a273827352739173ba81b7818471874132a09740b398b19884a7917498a387a3b7938193a983978391732173a0738741a34140313270a94087a38493b19381939143537143717031))).map Grid.toRows)
private def box27686_27_gram1950_run0 : Option (Grid 12) := box27686_27_gram1950_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1950_run0_eq : (box27686_27_gram1949_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b1849174b2a3819397839873b573a273827352739173ba81b7818471874132a09740b398b19884a7917498a387a3b7938193a983978391732173a0738741a34140313270a94087a38493b19381939143537143717031)) = box27686_27_gram1950_run0 := by decide +kernel

private def box27686_27_gram1950_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1950_run0.bind (run row27686Orientation.signs 24 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b1849174b2a3819397839873b573a273827352739173))).map Grid.toRows)
private def box27686_27_gram1950_run32 : Option (Grid 12) := box27686_27_gram1950_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1950_run32_eq : (box27686_27_gram1950_run0.bind (run row27686Orientation.signs 24 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b1849174b2a3819397839873b573a273827352739173)) = box27686_27_gram1950_run32 := by decide +kernel

private theorem box27686_27_gram1950_run : box27686_27_gram1949_left.bind (run row27686Orientation.signs 56 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b1849174b2a3819397839873b573a273827352739173ba81b7818471874132a09740b398b19884a7917498a387a3b7938193a983978391732173a0738741a34140313270a94087a38493b19381939143537143717031) = box27686_27_gram1950_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b1849174b2a3819397839873b573a273827352739173ba81b7818471874132a09740b398b19884a7917498a387a3b7938193a983978391732173a0738741a34140313270a94087a38493b19381939143537143717031 box27686_27_gram1950_run0_eq (box27686_27_gram1950_run32_eq)

def box27686_27_gram1950 : Tree 12 := .close 56 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b1849174b2a3819397839873b573a273827352739173ba81b7818471874132a09740b398b19884a7917498a387a3b7938193a983978391732173a0738741a34140313270a94087a38493b19381939143537143717031
private theorem box27686_27_gram1950_checked : box27686_27_gram1950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1949_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1950_run (by decide +kernel)

private def box27686_27_gram1951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1949_right.bind (run row27686Orientation.signs 32 0x7152753221b852b6b175b2658193b5739173b792b2819740b7a8b398b19852b6b265b184917492a3819397839873b573a2738273527391739073ba81b781b28184718271874192a032a0a9409740b398b198b18498a387a3b7938193a9839783b1838273917321739073a341403184a032a03270a940974087a38493819397839173a07380739143537143717031))).map Grid.toRows)
private def box27686_27_gram1951_run0 : Option (Grid 12) := box27686_27_gram1951_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1951_run0_eq : (box27686_27_gram1949_right.bind (run row27686Orientation.signs 32 0x7152753221b852b6b175b2658193b5739173b792b2819740b7a8b398b19852b6b265b184917492a3819397839873b573a2738273527391739073ba81b781b28184718271874192a032a0a9409740b398b198b18498a387a3b7938193a9839783b1838273917321739073a341403184a032a03270a940974087a38493819397839173a07380739143537143717031)) = box27686_27_gram1951_run0 := by decide +kernel

private def box27686_27_gram1951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1951_run0.bind (run row27686Orientation.signs 32 0x7152753221b852b6b175b2658193b5739173b792b2819740b7a8b398b19852b6b265b184917492a3819397839873b573a2738273527391739073ba81b781b28184718271874192a032a0a9409740))).map Grid.toRows)
private def box27686_27_gram1951_run32 : Option (Grid 12) := box27686_27_gram1951_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1951_run32_eq : (box27686_27_gram1951_run0.bind (run row27686Orientation.signs 32 0x7152753221b852b6b175b2658193b5739173b792b2819740b7a8b398b19852b6b265b184917492a3819397839873b573a2738273527391739073ba81b781b28184718271874192a032a0a9409740)) = box27686_27_gram1951_run32 := by decide +kernel

private def box27686_27_gram1951_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1951_run32.bind (run row27686Orientation.signs 7 0x7152753221b852b6b175b2658193))).map Grid.toRows)
private def box27686_27_gram1951_run64 : Option (Grid 12) := box27686_27_gram1951_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1951_run64_eq : (box27686_27_gram1951_run32.bind (run row27686Orientation.signs 7 0x7152753221b852b6b175b2658193)) = box27686_27_gram1951_run64 := by decide +kernel

private theorem box27686_27_gram1951_run : box27686_27_gram1949_right.bind (run row27686Orientation.signs 71 0x7152753221b852b6b175b2658193b5739173b792b2819740b7a8b398b19852b6b265b184917492a3819397839873b573a2738273527391739073ba81b781b28184718271874192a032a0a9409740b398b198b18498a387a3b7938193a9839783b1838273917321739073a341403184a032a03270a940974087a38493819397839173a07380739143537143717031) = box27686_27_gram1951_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x7152753221b852b6b175b2658193b5739173b792b2819740b7a8b398b19852b6b265b184917492a3819397839873b573a2738273527391739073ba81b781b28184718271874192a032a0a9409740b398b198b18498a387a3b7938193a9839783b1838273917321739073a341403184a032a03270a940974087a38493819397839173a07380739143537143717031 box27686_27_gram1951_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x7152753221b852b6b175b2658193b5739173b792b2819740b7a8b398b19852b6b265b184917492a3819397839873b573a2738273527391739073ba81b781b28184718271874192a032a0a9409740 box27686_27_gram1951_run32_eq (box27686_27_gram1951_run64_eq))

def box27686_27_gram1951 : Tree 12 := .close 71 0x7152753221b852b6b175b2658193b5739173b792b2819740b7a8b398b19852b6b265b184917492a3819397839873b573a2738273527391739073ba81b781b28184718271874192a032a0a9409740b398b198b18498a387a3b7938193a9839783b1838273917321739073a341403184a032a03270a940974087a38493819397839173a07380739143537143717031
private theorem box27686_27_gram1951_checked : box27686_27_gram1951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1949_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1951_run (by decide +kernel)

def box27686_27_gram1949 : Tree 12 := .split 21 0xb39898a390a3a98397839873a9409840974084a787a380a3a073a051a341403175a1a471437197317031 3 7 (49972887551607) box27686_27_gram1950 box27686_27_gram1951
private theorem box27686_27_gram1949_checked : box27686_27_gram1949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1948_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1949_run box27686_27_gram1949_left_eq box27686_27_gram1949_right_eq box27686_27_gram1950_checked box27686_27_gram1951_checked

private def box27686_27_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1948_right.bind (run row27686Orientation.signs 13 0xa940984080738471a05184a787a3a341403187a175a1a4714371))).map Grid.toRows)
private def box27686_27_gram1952_run0 : Option (Grid 12) := box27686_27_gram1952_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1952_run0_eq : (box27686_27_gram1948_right.bind (run row27686Orientation.signs 13 0xa940984080738471a05184a787a3a341403187a175a1a4714371)) = box27686_27_gram1952_run0 := by decide +kernel

private theorem box27686_27_gram1952_run : box27686_27_gram1948_right.bind (run row27686Orientation.signs 13 0xa940984080738471a05184a787a3a341403187a175a1a4714371) = box27686_27_gram1952_run0 :=
  box27686_27_gram1952_run0_eq

private def box27686_27_gram1952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1952_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram1952_left : Option (Grid 12) := box27686_27_gram1952_leftRows.map Grid.ofRows
private theorem box27686_27_gram1952_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1952_run0 0 0 3 7 (49972887551607) false = box27686_27_gram1952_left := by decide +kernel

private def box27686_27_gram1952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1952_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram1952_right : Option (Grid 12) := box27686_27_gram1952_rightRows.map Grid.ofRows
private theorem box27686_27_gram1952_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1952_run0 0 0 3 7 (49972887551607) true = box27686_27_gram1952_right := by decide +kernel

private def box27686_27_gram1953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1952_left.bind (run row27686Orientation.signs 32 0x409898b696718621762186b996b896a561a59671a621862161a5827380738741a62161a58471a62161a5819397839873a65376926352957192a0a9409740914087a392a3a9839873a27352732173a07390436372a34140313270974097a387a384939143a371537143717031))).map Grid.toRows)
private def box27686_27_gram1953_run0 : Option (Grid 12) := box27686_27_gram1953_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1953_run0_eq : (box27686_27_gram1952_left.bind (run row27686Orientation.signs 32 0x409898b696718621762186b996b896a561a59671a621862161a5827380738741a62161a58471a62161a5819397839873a65376926352957192a0a9409740914087a392a3a9839873a27352732173a07390436372a34140313270974097a387a384939143a371537143717031)) = box27686_27_gram1953_run0 := by decide +kernel

private def box27686_27_gram1953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1953_run0.bind (run row27686Orientation.signs 22 0x409898b696718621762186b996b896a561a59671a621862161a5827380738741a62161a58471a62161a58193))).map Grid.toRows)
private def box27686_27_gram1953_run32 : Option (Grid 12) := box27686_27_gram1953_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1953_run32_eq : (box27686_27_gram1953_run0.bind (run row27686Orientation.signs 22 0x409898b696718621762186b996b896a561a59671a621862161a5827380738741a62161a58471a62161a58193)) = box27686_27_gram1953_run32 := by decide +kernel

private theorem box27686_27_gram1953_run : box27686_27_gram1952_left.bind (run row27686Orientation.signs 54 0x409898b696718621762186b996b896a561a59671a621862161a5827380738741a62161a58471a62161a5819397839873a65376926352957192a0a9409740914087a392a3a9839873a27352732173a07390436372a34140313270974097a387a384939143a371537143717031) = box27686_27_gram1953_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409898b696718621762186b996b896a561a59671a621862161a5827380738741a62161a58471a62161a5819397839873a65376926352957192a0a9409740914087a392a3a9839873a27352732173a07390436372a34140313270974097a387a384939143a371537143717031 box27686_27_gram1953_run0_eq (box27686_27_gram1953_run32_eq)

def box27686_27_gram1953 : Tree 12 := .close 54 0x409898b696718621762186b996b896a561a59671a621862161a5827380738741a62161a58471a62161a5819397839873a65376926352957192a0a9409740914087a392a3a9839873a27352732173a07390436372a34140313270974097a387a384939143a371537143717031
private theorem box27686_27_gram1953_checked : box27686_27_gram1953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1952_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1953_run (by decide +kernel)

private def box27686_27_gram1954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1952_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a59671a6218621762161a576a2a62161a5a62161a582738741a62161a58471a62161a581939783a65363529873a273527321736372a3413270974097a387a3849391439043a371537143717031))).map Grid.toRows)
private def box27686_27_gram1954_run0 : Option (Grid 12) := box27686_27_gram1954_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1954_run0_eq : (box27686_27_gram1952_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a59671a6218621762161a576a2a62161a5a62161a582738741a62161a58471a62161a581939783a65363529873a273527321736372a3413270974097a387a3849391439043a371537143717031)) = box27686_27_gram1954_run0 := by decide +kernel

private def box27686_27_gram1954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1954_run0.bind (run row27686Orientation.signs 13 0x98b696718621762186b996b861a59671a6218621762161a576a2))).map Grid.toRows)
private def box27686_27_gram1954_run32 : Option (Grid 12) := box27686_27_gram1954_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1954_run32_eq : (box27686_27_gram1954_run0.bind (run row27686Orientation.signs 13 0x98b696718621762186b996b861a59671a6218621762161a576a2)) = box27686_27_gram1954_run32 := by decide +kernel

private theorem box27686_27_gram1954_run : box27686_27_gram1952_right.bind (run row27686Orientation.signs 45 0x98b696718621762186b996b861a59671a6218621762161a576a2a62161a5a62161a582738741a62161a58471a62161a581939783a65363529873a273527321736372a3413270974097a387a3849391439043a371537143717031) = box27686_27_gram1954_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b696718621762186b996b861a59671a6218621762161a576a2a62161a5a62161a582738741a62161a58471a62161a581939783a65363529873a273527321736372a3413270974097a387a3849391439043a371537143717031 box27686_27_gram1954_run0_eq (box27686_27_gram1954_run32_eq)

def box27686_27_gram1954 : Tree 12 := .close 45 0x98b696718621762186b996b861a59671a6218621762161a576a2a62161a5a62161a582738741a62161a58471a62161a581939783a65363529873a273527321736372a3413270974097a387a3849391439043a371537143717031
private theorem box27686_27_gram1954_checked : box27686_27_gram1954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1952_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1954_run (by decide +kernel)

def box27686_27_gram1952 : Tree 12 := .split 13 0xa940984080738471a05184a787a3a341403187a175a1a4714371 3 7 (49972887551607) box27686_27_gram1953 box27686_27_gram1954
private theorem box27686_27_gram1952_checked : box27686_27_gram1952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1948_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1952_run box27686_27_gram1952_left_eq box27686_27_gram1952_right_eq box27686_27_gram1953_checked box27686_27_gram1954_checked

def box27686_27_gram1948 : Tree 12 := .split 0 0x0 1 7 (-84162388267941) box27686_27_gram1949 box27686_27_gram1952
private theorem box27686_27_gram1948_checked : box27686_27_gram1948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1942_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1948_run box27686_27_gram1948_left_eq box27686_27_gram1948_right_eq box27686_27_gram1949_checked box27686_27_gram1952_checked

def box27686_27_gram1942 : Tree 12 := .split 6 0x923040313270507343717031 1 10 (129890654105473) box27686_27_gram1943 box27686_27_gram1948
theorem box27686_27_gram1942_checked : box27686_27_gram1942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1941_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1942_run box27686_27_gram1942_left_eq box27686_27_gram1942_right_eq box27686_27_gram1943_checked box27686_27_gram1948_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
