module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1409_right.bind (run row27686Orientation.signs 4 0xa051923050737031))).map Grid.toRows)
private def box27686_18_gram1423_run0 : Option (Grid 12) := box27686_18_gram1423_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1423_run0_eq : (box27686_18_gram1409_right.bind (run row27686Orientation.signs 4 0xa051923050737031)) = box27686_18_gram1423_run0 := by decide +kernel

private theorem box27686_18_gram1423_run : box27686_18_gram1409_right.bind (run row27686Orientation.signs 4 0xa051923050737031) = box27686_18_gram1423_run0 :=
  box27686_18_gram1423_run0_eq

private def box27686_18_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1423_run0 0 0 1 7 (-57813678873001) false).map Grid.toRows)
private def box27686_18_gram1423_left : Option (Grid 12) := box27686_18_gram1423_leftRows.map Grid.ofRows
private theorem box27686_18_gram1423_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1423_run0 0 0 1 7 (-57813678873001) false = box27686_18_gram1423_left := by decide +kernel

private def box27686_18_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1423_run0 0 0 1 7 (-57813678873001) true).map Grid.toRows)
private def box27686_18_gram1423_right : Option (Grid 12) := box27686_18_gram1423_rightRows.map Grid.ofRows
private theorem box27686_18_gram1423_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1423_run0 0 0 1 7 (-57813678873001) true = box27686_18_gram1423_right := by decide +kernel

private def box27686_18_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1423_left.bind (run row27686Orientation.signs 18 0x849381939840849384a0984080734031327084a787a3a0739143a4718471a37143717031))).map Grid.toRows)
private def box27686_18_gram1424_run0 : Option (Grid 12) := box27686_18_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1424_run0_eq : (box27686_18_gram1423_left.bind (run row27686Orientation.signs 18 0x849381939840849384a0984080734031327084a787a3a0739143a4718471a37143717031)) = box27686_18_gram1424_run0 := by decide +kernel

private theorem box27686_18_gram1424_run : box27686_18_gram1423_left.bind (run row27686Orientation.signs 18 0x849381939840849384a0984080734031327084a787a3a0739143a4718471a37143717031) = box27686_18_gram1424_run0 :=
  box27686_18_gram1424_run0_eq

private def box27686_18_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1424_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1424_left : Option (Grid 12) := box27686_18_gram1424_leftRows.map Grid.ofRows
private theorem box27686_18_gram1424_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1424_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1424_left := by decide +kernel

private def box27686_18_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1424_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1424_right : Option (Grid 12) := box27686_18_gram1424_rightRows.map Grid.ofRows
private theorem box27686_18_gram1424_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1424_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1424_right := by decide +kernel

private def box27686_18_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1424_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b2818741849021803270b398b19882a7b597b7857094b18491749783b57382738173807387a185a1b781957185718741903184909840b398b198b7938193b18391738471973190319840b39891749783807387a184a198408193527391739843537184a091749783a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram1425_run0 : Option (Grid 12) := box27686_18_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1425_run0_eq : (box27686_18_gram1424_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b2818741849021803270b398b19882a7b597b7857094b18491749783b57382738173807387a185a1b781957185718741903184909840b398b198b7938193b18391738471973190319840b39891749783807387a184a198408193527391739843537184a091749783a073807387a175a1a471a371)) = box27686_18_gram1425_run0 := by decide +kernel

private def box27686_18_gram1425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1425_run0.bind (run row27686Orientation.signs 31 0xb265b273b753b562b781b2818741849021803270b398b19882a7b597b7857094b18491749783b57382738173807387a185a1b78195718571874190318490))).map Grid.toRows)
private def box27686_18_gram1425_run32 : Option (Grid 12) := box27686_18_gram1425_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1425_run32_eq : (box27686_18_gram1425_run0.bind (run row27686Orientation.signs 31 0xb265b273b753b562b781b2818741849021803270b398b19882a7b597b7857094b18491749783b57382738173807387a185a1b78195718571874190318490)) = box27686_18_gram1425_run32 := by decide +kernel

private theorem box27686_18_gram1425_run : box27686_18_gram1424_left.bind (run row27686Orientation.signs 63 0xb265b273b753b562b781b2818741849021803270b398b19882a7b597b7857094b18491749783b57382738173807387a185a1b781957185718741903184909840b398b198b7938193b18391738471973190319840b39891749783807387a184a198408193527391739843537184a091749783a073807387a175a1a471a371) = box27686_18_gram1425_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb265b273b753b562b781b2818741849021803270b398b19882a7b597b7857094b18491749783b57382738173807387a185a1b781957185718741903184909840b398b198b7938193b18391738471973190319840b39891749783807387a184a198408193527391739843537184a091749783a073807387a175a1a471a371 box27686_18_gram1425_run0_eq (box27686_18_gram1425_run32_eq)

def box27686_18_gram1425 : Tree 12 := .close 63 0xb265b273b753b562b781b2818741849021803270b398b19882a7b597b7857094b18491749783b57382738173807387a185a1b781957185718741903184909840b398b198b7938193b18391738471973190319840b39891749783807387a184a198408193527391739843537184a091749783a073807387a175a1a471a371
private theorem box27686_18_gram1425_checked : box27686_18_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1424_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1425_run (by decide +kernel)

private def box27686_18_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1424_right.bind (run row27686Orientation.signs 17 0x87a1a05150319840819391435371403198a084a0a94043a7a07375a1a471a371a051))).map Grid.toRows)
private def box27686_18_gram1426_run0 : Option (Grid 12) := box27686_18_gram1426_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1426_run0_eq : (box27686_18_gram1424_right.bind (run row27686Orientation.signs 17 0x87a1a05150319840819391435371403198a084a0a94043a7a07375a1a471a371a051)) = box27686_18_gram1426_run0 := by decide +kernel

private theorem box27686_18_gram1426_run : box27686_18_gram1424_right.bind (run row27686Orientation.signs 17 0x87a1a05150319840819391435371403198a084a0a94043a7a07375a1a471a371a051) = box27686_18_gram1426_run0 :=
  box27686_18_gram1426_run0_eq

private def box27686_18_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1426_run0 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram1426_left : Option (Grid 12) := box27686_18_gram1426_leftRows.map Grid.ofRows
private theorem box27686_18_gram1426_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1426_run0 0 0 3 7 (82254508546925) false = box27686_18_gram1426_left := by decide +kernel

private def box27686_18_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1426_run0 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram1426_right : Option (Grid 12) := box27686_18_gram1426_rightRows.map Grid.ofRows
private theorem box27686_18_gram1426_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1426_run0 0 0 3 7 (82254508546925) true = box27686_18_gram1426_right := by decide +kernel

private def box27686_18_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1426_left.bind (run row27686Orientation.signs 32 0x98b69675967186217621984096b861a5a65376926352957184718621984082a792a397838273527380736372615287a1874184a032a097408493819352732173807391439043769287a1a0515031403192a03270a9409840974043a78193a9839783a273807391439043a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram1427_run0 : Option (Grid 12) := box27686_18_gram1427_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1427_run0_eq : (box27686_18_gram1426_left.bind (run row27686Orientation.signs 32 0x98b69675967186217621984096b861a5a65376926352957184718621984082a792a397838273527380736372615287a1874184a032a097408493819352732173807391439043769287a1a0515031403192a03270a9409840974043a78193a9839783a273807391439043a3715371437170313270)) = box27686_18_gram1427_run0 := by decide +kernel

private def box27686_18_gram1427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1427_run0.bind (run row27686Orientation.signs 26 0x98b69675967186217621984096b861a5a65376926352957184718621984082a792a397838273527380736372615287a1874184a0))).map Grid.toRows)
private def box27686_18_gram1427_run32 : Option (Grid 12) := box27686_18_gram1427_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1427_run32_eq : (box27686_18_gram1427_run0.bind (run row27686Orientation.signs 26 0x98b69675967186217621984096b861a5a65376926352957184718621984082a792a397838273527380736372615287a1874184a0)) = box27686_18_gram1427_run32 := by decide +kernel

private theorem box27686_18_gram1427_run : box27686_18_gram1426_left.bind (run row27686Orientation.signs 58 0x98b69675967186217621984096b861a5a65376926352957184718621984082a792a397838273527380736372615287a1874184a032a097408493819352732173807391439043769287a1a0515031403192a03270a9409840974043a78193a9839783a273807391439043a3715371437170313270) = box27686_18_gram1427_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x98b69675967186217621984096b861a5a65376926352957184718621984082a792a397838273527380736372615287a1874184a032a097408493819352732173807391439043769287a1a0515031403192a03270a9409840974043a78193a9839783a273807391439043a3715371437170313270 box27686_18_gram1427_run0_eq (box27686_18_gram1427_run32_eq)

def box27686_18_gram1427 : Tree 12 := .close 58 0x98b69675967186217621984096b861a5a65376926352957184718621984082a792a397838273527380736372615287a1874184a032a097408493819352732173807391439043769287a1a0515031403192a03270a9409840974043a78193a9839783a273807391439043a3715371437170313270
private theorem box27686_18_gram1427_checked : box27686_18_gram1427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1426_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1427_run (by decide +kernel)

private def box27686_18_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1426_right.bind (run row27686Orientation.signs 32 0x715252b6b281b19882a7b597b197b781957187419840b184b7939783b1838273807387a19740b39884938193978352732173984391439043403184a0327043a78073a3717031))).map Grid.toRows)
private def box27686_18_gram1428_run0 : Option (Grid 12) := box27686_18_gram1428_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1428_run0_eq : (box27686_18_gram1426_right.bind (run row27686Orientation.signs 32 0x715252b6b281b19882a7b597b197b781957187419840b184b7939783b1838273807387a19740b39884938193978352732173984391439043403184a0327043a78073a3717031)) = box27686_18_gram1428_run0 := by decide +kernel

private def box27686_18_gram1428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1428_run0.bind (run row27686Orientation.signs 3 0x715252b6b281))).map Grid.toRows)
private def box27686_18_gram1428_run32 : Option (Grid 12) := box27686_18_gram1428_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1428_run32_eq : (box27686_18_gram1428_run0.bind (run row27686Orientation.signs 3 0x715252b6b281)) = box27686_18_gram1428_run32 := by decide +kernel

private theorem box27686_18_gram1428_run : box27686_18_gram1426_right.bind (run row27686Orientation.signs 35 0x715252b6b281b19882a7b597b197b781957187419840b184b7939783b1838273807387a19740b39884938193978352732173984391439043403184a0327043a78073a3717031) = box27686_18_gram1428_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x715252b6b281b19882a7b597b197b781957187419840b184b7939783b1838273807387a19740b39884938193978352732173984391439043403184a0327043a78073a3717031 box27686_18_gram1428_run0_eq (box27686_18_gram1428_run32_eq)

def box27686_18_gram1428 : Tree 12 := .close 35 0x715252b6b281b19882a7b597b197b781957187419840b184b7939783b1838273807387a19740b39884938193978352732173984391439043403184a0327043a78073a3717031
private theorem box27686_18_gram1428_checked : box27686_18_gram1428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1426_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1428_run (by decide +kernel)

def box27686_18_gram1426 : Tree 12 := .split 17 0x87a1a05150319840819391435371403198a084a0a94043a7a07375a1a471a371a051 3 7 (82254508546925) box27686_18_gram1427 box27686_18_gram1428
private theorem box27686_18_gram1426_checked : box27686_18_gram1426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1424_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1426_run box27686_18_gram1426_left_eq box27686_18_gram1426_right_eq box27686_18_gram1427_checked box27686_18_gram1428_checked

def box27686_18_gram1424 : Tree 12 := .split 18 0x849381939840849384a0984080734031327084a787a3a0739143a4718471a37143717031 1 10 (126806222895172) box27686_18_gram1425 box27686_18_gram1426
private theorem box27686_18_gram1424_checked : box27686_18_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1423_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1424_run box27686_18_gram1424_left_eq box27686_18_gram1424_right_eq box27686_18_gram1425_checked box27686_18_gram1426_checked

private def box27686_18_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1423_right.bind (run row27686Orientation.signs 6 0x403143a787a3a471a3717031))).map Grid.toRows)
private def box27686_18_gram1429_run0 : Option (Grid 12) := box27686_18_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1429_run0_eq : (box27686_18_gram1423_right.bind (run row27686Orientation.signs 6 0x403143a787a3a471a3717031)) = box27686_18_gram1429_run0 := by decide +kernel

private theorem box27686_18_gram1429_run : box27686_18_gram1423_right.bind (run row27686Orientation.signs 6 0x403143a787a3a471a3717031) = box27686_18_gram1429_run0 :=
  box27686_18_gram1429_run0_eq

private def box27686_18_gram1429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1429_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1429_left : Option (Grid 12) := box27686_18_gram1429_leftRows.map Grid.ofRows
private theorem box27686_18_gram1429_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1429_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1429_left := by decide +kernel

private def box27686_18_gram1429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1429_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1429_right : Option (Grid 12) := box27686_18_gram1429_rightRows.map Grid.ofRows
private theorem box27686_18_gram1429_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1429_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1429_right := by decide +kernel

private def box27686_18_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1429_left.bind (run row27686Orientation.signs 12 0x87a181939143984084a743a787a3807387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram1430_run0 : Option (Grid 12) := box27686_18_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1430_run0_eq : (box27686_18_gram1429_left.bind (run row27686Orientation.signs 12 0x87a181939143984084a743a787a3807387a175a1a471a371)) = box27686_18_gram1430_run0 := by decide +kernel

private theorem box27686_18_gram1430_run : box27686_18_gram1429_left.bind (run row27686Orientation.signs 12 0x87a181939143984084a743a787a3807387a175a1a471a371) = box27686_18_gram1430_run0 :=
  box27686_18_gram1430_run0_eq

private def box27686_18_gram1430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1430_run0 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram1430_left : Option (Grid 12) := box27686_18_gram1430_leftRows.map Grid.ofRows
private theorem box27686_18_gram1430_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1430_run0 0 0 3 7 (82254508546925) false = box27686_18_gram1430_left := by decide +kernel

private def box27686_18_gram1430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1430_run0 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram1430_right : Option (Grid 12) := box27686_18_gram1430_rightRows.map Grid.ofRows
private theorem box27686_18_gram1430_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1430_run0 0 0 3 7 (82254508546925) true = box27686_18_gram1430_right := by decide +kernel

private def box27686_18_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1430_left.bind (run row27686Orientation.signs 32 0x826186b996b86175827387a1967186217621984061a58193a65376926352973184a092a0a940984084939783a27382735273217380739043637287a1403132708193a983a073765391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram1431_run0 : Option (Grid 12) := box27686_18_gram1431_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1431_run0_eq : (box27686_18_gram1430_left.bind (run row27686Orientation.signs 32 0x826186b996b86175827387a1967186217621984061a58193a65376926352973184a092a0a940984084939783a27382735273217380739043637287a1403132708193a983a073765391436372a072a3715371437170313270)) = box27686_18_gram1431_run0 := by decide +kernel

private def box27686_18_gram1431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1431_run0.bind (run row27686Orientation.signs 12 0x826186b996b86175827387a1967186217621984061a58193))).map Grid.toRows)
private def box27686_18_gram1431_run32 : Option (Grid 12) := box27686_18_gram1431_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1431_run32_eq : (box27686_18_gram1431_run0.bind (run row27686Orientation.signs 12 0x826186b996b86175827387a1967186217621984061a58193)) = box27686_18_gram1431_run32 := by decide +kernel

private theorem box27686_18_gram1431_run : box27686_18_gram1430_left.bind (run row27686Orientation.signs 44 0x826186b996b86175827387a1967186217621984061a58193a65376926352973184a092a0a940984084939783a27382735273217380739043637287a1403132708193a983a073765391436372a072a3715371437170313270) = box27686_18_gram1431_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b86175827387a1967186217621984061a58193a65376926352973184a092a0a940984084939783a27382735273217380739043637287a1403132708193a983a073765391436372a072a3715371437170313270 box27686_18_gram1431_run0_eq (box27686_18_gram1431_run32_eq)

def box27686_18_gram1431 : Tree 12 := .close 44 0x826186b996b86175827387a1967186217621984061a58193a65376926352973184a092a0a940984084939783a27382735273217380739043637287a1403132708193a983a073765391436372a072a3715371437170313270
private theorem box27686_18_gram1431_checked : box27686_18_gram1431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1430_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1431_run (by decide +kernel)

private def box27686_18_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1430_right.bind (run row27686Orientation.signs 32 0x98b696759671957197318621762182a0984096b861a59174978382738073769287a18471a621862192a0984061a58193a653635282738073637287a184a0984084938193a2735273217380739143769292a03270a94043a7a9839783a273a073a072a3715371973170313270))).map Grid.toRows)
private def box27686_18_gram1432_run0 : Option (Grid 12) := box27686_18_gram1432_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1432_run0_eq : (box27686_18_gram1430_right.bind (run row27686Orientation.signs 32 0x98b696759671957197318621762182a0984096b861a59174978382738073769287a18471a621862192a0984061a58193a653635282738073637287a184a0984084938193a2735273217380739143769292a03270a94043a7a9839783a273a073a072a3715371973170313270)) = box27686_18_gram1432_run0 := by decide +kernel

private def box27686_18_gram1432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1432_run0.bind (run row27686Orientation.signs 22 0x98b696759671957197318621762182a0984096b861a59174978382738073769287a18471a621862192a09840))).map Grid.toRows)
private def box27686_18_gram1432_run32 : Option (Grid 12) := box27686_18_gram1432_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1432_run32_eq : (box27686_18_gram1432_run0.bind (run row27686Orientation.signs 22 0x98b696759671957197318621762182a0984096b861a59174978382738073769287a18471a621862192a09840)) = box27686_18_gram1432_run32 := by decide +kernel

private theorem box27686_18_gram1432_run : box27686_18_gram1430_right.bind (run row27686Orientation.signs 54 0x98b696759671957197318621762182a0984096b861a59174978382738073769287a18471a621862192a0984061a58193a653635282738073637287a184a0984084938193a2735273217380739143769292a03270a94043a7a9839783a273a073a072a3715371973170313270) = box27686_18_gram1432_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b696759671957197318621762182a0984096b861a59174978382738073769287a18471a621862192a0984061a58193a653635282738073637287a184a0984084938193a2735273217380739143769292a03270a94043a7a9839783a273a073a072a3715371973170313270 box27686_18_gram1432_run0_eq (box27686_18_gram1432_run32_eq)

def box27686_18_gram1432 : Tree 12 := .close 54 0x98b696759671957197318621762182a0984096b861a59174978382738073769287a18471a621862192a0984061a58193a653635282738073637287a184a0984084938193a2735273217380739143769292a03270a94043a7a9839783a273a073a072a3715371973170313270
private theorem box27686_18_gram1432_checked : box27686_18_gram1432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1430_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1432_run (by decide +kernel)

def box27686_18_gram1430 : Tree 12 := .split 12 0x87a181939143984084a743a787a3807387a175a1a471a371 3 7 (82254508546925) box27686_18_gram1431 box27686_18_gram1432
private theorem box27686_18_gram1430_checked : box27686_18_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1429_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1430_run box27686_18_gram1430_left_eq box27686_18_gram1430_right_eq box27686_18_gram1431_checked box27686_18_gram1432_checked

private def box27686_18_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1429_right.bind (run row27686Orientation.signs 11 0x98a084a08073a94084a743a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_18_gram1433_run0 : Option (Grid 12) := box27686_18_gram1433_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1433_run0_eq : (box27686_18_gram1429_right.bind (run row27686Orientation.signs 11 0x98a084a08073a94084a743a787a3a07375a1a471a371)) = box27686_18_gram1433_run0 := by decide +kernel

private theorem box27686_18_gram1433_run : box27686_18_gram1429_right.bind (run row27686Orientation.signs 11 0x98a084a08073a94084a743a787a3a07375a1a471a371) = box27686_18_gram1433_run0 :=
  box27686_18_gram1433_run0_eq

private def box27686_18_gram1433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1433_run0 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram1433_left : Option (Grid 12) := box27686_18_gram1433_leftRows.map Grid.ofRows
private theorem box27686_18_gram1433_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1433_run0 0 0 3 7 (82254508546925) false = box27686_18_gram1433_left := by decide +kernel

private def box27686_18_gram1433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1433_run0 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram1433_right : Option (Grid 12) := box27686_18_gram1433_rightRows.map Grid.ofRows
private theorem box27686_18_gram1433_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1433_run0 0 0 3 7 (82254508546925) true = box27686_18_gram1433_right := by decide +kernel

private def box27686_18_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1433_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759671957186217621984082a761a5978382738073a6537692635287a184a092a0a9408193a27352732173807398439143904363728471a05197315031403184a03270984043a732a787a38493819380739143a072a371537143717031))).map Grid.toRows)
private def box27686_18_gram1434_run0 : Option (Grid 12) := box27686_18_gram1434_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1434_run0_eq : (box27686_18_gram1433_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759671957186217621984082a761a5978382738073a6537692635287a184a092a0a9408193a27352732173807398439143904363728471a05197315031403184a03270984043a732a787a38493819380739143a072a371537143717031)) = box27686_18_gram1434_run0 := by decide +kernel

private def box27686_18_gram1434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1434_run0.bind (run row27686Orientation.signs 18 0x86b996b898b696759671957186217621984082a761a5978382738073a6537692635287a1))).map Grid.toRows)
private def box27686_18_gram1434_run32 : Option (Grid 12) := box27686_18_gram1434_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1434_run32_eq : (box27686_18_gram1434_run0.bind (run row27686Orientation.signs 18 0x86b996b898b696759671957186217621984082a761a5978382738073a6537692635287a1)) = box27686_18_gram1434_run32 := by decide +kernel

private theorem box27686_18_gram1434_run : box27686_18_gram1433_left.bind (run row27686Orientation.signs 50 0x86b996b898b696759671957186217621984082a761a5978382738073a6537692635287a184a092a0a9408193a27352732173807398439143904363728471a05197315031403184a03270984043a732a787a38493819380739143a072a371537143717031) = box27686_18_gram1434_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86b996b898b696759671957186217621984082a761a5978382738073a6537692635287a184a092a0a9408193a27352732173807398439143904363728471a05197315031403184a03270984043a732a787a38493819380739143a072a371537143717031 box27686_18_gram1434_run0_eq (box27686_18_gram1434_run32_eq)

def box27686_18_gram1434 : Tree 12 := .close 50 0x86b996b898b696759671957186217621984082a761a5978382738073a6537692635287a184a092a0a9408193a27352732173807398439143904363728471a05197315031403184a03270984043a732a787a38493819380739143a072a371537143717031
private theorem box27686_18_gram1434_checked : box27686_18_gram1434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1433_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1434_run (by decide +kernel)

private def box27686_18_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1433_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675957186217621984061a58273a6537692635287a1973184a092a0a940213021a784938193a27352738073914390436372a051503140313270984043a732a787a384938073a072a371537143717031))).map Grid.toRows)
private def box27686_18_gram1435_run0 : Option (Grid 12) := box27686_18_gram1435_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1435_run0_eq : (box27686_18_gram1433_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675957186217621984061a58273a6537692635287a1973184a092a0a940213021a784938193a27352738073914390436372a051503140313270984043a732a787a384938073a072a371537143717031)) = box27686_18_gram1435_run0 := by decide +kernel

private def box27686_18_gram1435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1435_run0.bind (run row27686Orientation.signs 11 0x86b996b898b69675957186217621984061a58273a653))).map Grid.toRows)
private def box27686_18_gram1435_run32 : Option (Grid 12) := box27686_18_gram1435_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1435_run32_eq : (box27686_18_gram1435_run0.bind (run row27686Orientation.signs 11 0x86b996b898b69675957186217621984061a58273a653)) = box27686_18_gram1435_run32 := by decide +kernel

private theorem box27686_18_gram1435_run : box27686_18_gram1433_right.bind (run row27686Orientation.signs 43 0x86b996b898b69675957186217621984061a58273a6537692635287a1973184a092a0a940213021a784938193a27352738073914390436372a051503140313270984043a732a787a384938073a072a371537143717031) = box27686_18_gram1435_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b69675957186217621984061a58273a6537692635287a1973184a092a0a940213021a784938193a27352738073914390436372a051503140313270984043a732a787a384938073a072a371537143717031 box27686_18_gram1435_run0_eq (box27686_18_gram1435_run32_eq)

def box27686_18_gram1435 : Tree 12 := .close 43 0x86b996b898b69675957186217621984061a58273a6537692635287a1973184a092a0a940213021a784938193a27352738073914390436372a051503140313270984043a732a787a384938073a072a371537143717031
private theorem box27686_18_gram1435_checked : box27686_18_gram1435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1433_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1435_run (by decide +kernel)

def box27686_18_gram1433 : Tree 12 := .split 11 0x98a084a08073a94084a743a787a3a07375a1a471a371 3 7 (82254508546925) box27686_18_gram1434 box27686_18_gram1435
private theorem box27686_18_gram1433_checked : box27686_18_gram1433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1429_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1433_run box27686_18_gram1433_left_eq box27686_18_gram1433_right_eq box27686_18_gram1434_checked box27686_18_gram1435_checked

def box27686_18_gram1429 : Tree 12 := .split 6 0x403143a787a3a471a3717031 1 10 (126806222895172) box27686_18_gram1430 box27686_18_gram1433
private theorem box27686_18_gram1429_checked : box27686_18_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1423_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1429_run box27686_18_gram1429_left_eq box27686_18_gram1429_right_eq box27686_18_gram1430_checked box27686_18_gram1433_checked

def box27686_18_gram1423 : Tree 12 := .split 4 0xa051923050737031 1 7 (-57813678873001) box27686_18_gram1424 box27686_18_gram1429
theorem box27686_18_gram1423_checked : box27686_18_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1409_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1423_run box27686_18_gram1423_left_eq box27686_18_gram1423_right_eq box27686_18_gram1424_checked box27686_18_gram1429_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
