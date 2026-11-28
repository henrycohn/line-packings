module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1347_right.bind (run row27686Orientation.signs 4 0xa051923050737031))).map Grid.toRows)
private def box27686_17_gram1359_run0 : Option (Grid 12) := box27686_17_gram1359_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1359_run0_eq : (box27686_17_gram1347_right.bind (run row27686Orientation.signs 4 0xa051923050737031)) = box27686_17_gram1359_run0 := by decide +kernel

private theorem box27686_17_gram1359_run : box27686_17_gram1347_right.bind (run row27686Orientation.signs 4 0xa051923050737031) = box27686_17_gram1359_run0 :=
  box27686_17_gram1359_run0_eq

private def box27686_17_gram1359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1359_run0 0 0 1 7 (-57337508458919) false).map Grid.toRows)
private def box27686_17_gram1359_left : Option (Grid 12) := box27686_17_gram1359_leftRows.map Grid.ofRows
private theorem box27686_17_gram1359_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1359_run0 0 0 1 7 (-57337508458919) false = box27686_17_gram1359_left := by decide +kernel

private def box27686_17_gram1359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1359_run0 0 0 1 7 (-57337508458919) true).map Grid.toRows)
private def box27686_17_gram1359_right : Option (Grid 12) := box27686_17_gram1359_rightRows.map Grid.ofRows
private theorem box27686_17_gram1359_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1359_run0 0 0 1 7 (-57337508458919) true = box27686_17_gram1359_right := by decide +kernel

private def box27686_17_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1359_left.bind (run row27686Orientation.signs 18 0x81939840849398a084a0a940984080734031327084a787a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram1360_run0 : Option (Grid 12) := box27686_17_gram1360_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1360_run0_eq : (box27686_17_gram1359_left.bind (run row27686Orientation.signs 18 0x81939840849398a084a0a940984080734031327084a787a3a0739143a471a37143717031)) = box27686_17_gram1360_run0 := by decide +kernel

private theorem box27686_17_gram1360_run : box27686_17_gram1359_left.bind (run row27686Orientation.signs 18 0x81939840849398a084a0a940984080734031327084a787a3a0739143a471a37143717031) = box27686_17_gram1360_run0 :=
  box27686_17_gram1360_run0_eq

private def box27686_17_gram1360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1360_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1360_left : Option (Grid 12) := box27686_17_gram1360_leftRows.map Grid.ofRows
private theorem box27686_17_gram1360_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1360_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1360_left := by decide +kernel

private def box27686_17_gram1360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1360_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1360_right : Option (Grid 12) := box27686_17_gram1360_rightRows.map Grid.ofRows
private theorem box27686_17_gram1360_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1360_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1360_right := by decide +kernel

private def box27686_17_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1360_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b28187312180b598b398b19882a7b597b297b197819398739173b781957185718741973192a08490a980a94098409174b7939783b1838273807387a184a1b398b1848193527391739843903184a091749783a273a073807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_17_gram1361_run0 : Option (Grid 12) := box27686_17_gram1361_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1361_run0_eq : (box27686_17_gram1360_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b28187312180b598b398b19882a7b597b297b197819398739173b781957185718741973192a08490a980a94098409174b7939783b1838273807387a184a1b398b1848193527391739843903184a091749783a273a073807387a175a1a471a371a051)) = box27686_17_gram1361_run0 := by decide +kernel

private def box27686_17_gram1361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1361_run0.bind (run row27686Orientation.signs 22 0xb265b273b753b562b781b28187312180b598b398b19882a7b597b297b197819398739173b781957185718741))).map Grid.toRows)
private def box27686_17_gram1361_run32 : Option (Grid 12) := box27686_17_gram1361_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1361_run32_eq : (box27686_17_gram1361_run0.bind (run row27686Orientation.signs 22 0xb265b273b753b562b781b28187312180b598b398b19882a7b597b297b197819398739173b781957185718741)) = box27686_17_gram1361_run32 := by decide +kernel

private theorem box27686_17_gram1361_run : box27686_17_gram1360_left.bind (run row27686Orientation.signs 54 0xb265b273b753b562b781b28187312180b598b398b19882a7b597b297b197819398739173b781957185718741973192a08490a980a94098409174b7939783b1838273807387a184a1b398b1848193527391739843903184a091749783a273a073807387a175a1a471a371a051) = box27686_17_gram1361_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb265b273b753b562b781b28187312180b598b398b19882a7b597b297b197819398739173b781957185718741973192a08490a980a94098409174b7939783b1838273807387a184a1b398b1848193527391739843903184a091749783a273a073807387a175a1a471a371a051 box27686_17_gram1361_run0_eq (box27686_17_gram1361_run32_eq)

def box27686_17_gram1361 : Tree 12 := .close 54 0xb265b273b753b562b781b28187312180b598b398b19882a7b597b297b197819398739173b781957185718741973192a08490a980a94098409174b7939783b1838273807387a184a1b398b1848193527391739843903184a091749783a273a073807387a175a1a471a371a051
private theorem box27686_17_gram1361_checked : box27686_17_gram1361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1360_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1361_run (by decide +kernel)

private def box27686_17_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1360_right.bind (run row27686Orientation.signs 16 0x87a1a051503184a08193914354715371984084a743a7807387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1362_run0 : Option (Grid 12) := box27686_17_gram1362_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1362_run0_eq : (box27686_17_gram1360_right.bind (run row27686Orientation.signs 16 0x87a1a051503184a08193914354715371984084a743a7807387a175a1a471a371)) = box27686_17_gram1362_run0 := by decide +kernel

private theorem box27686_17_gram1362_run : box27686_17_gram1360_right.bind (run row27686Orientation.signs 16 0x87a1a051503184a08193914354715371984084a743a7807387a175a1a471a371) = box27686_17_gram1362_run0 :=
  box27686_17_gram1362_run0_eq

private def box27686_17_gram1362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1362_run0 0 0 3 7 (81919266222924) false).map Grid.toRows)
private def box27686_17_gram1362_left : Option (Grid 12) := box27686_17_gram1362_leftRows.map Grid.ofRows
private theorem box27686_17_gram1362_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1362_run0 0 0 3 7 (81919266222924) false = box27686_17_gram1362_left := by decide +kernel

private def box27686_17_gram1362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1362_run0 0 0 3 7 (81919266222924) true).map Grid.toRows)
private def box27686_17_gram1362_right : Option (Grid 12) := box27686_17_gram1362_rightRows.map Grid.ofRows
private theorem box27686_17_gram1362_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1362_run0 0 0 3 7 (81919266222924) true = box27686_17_gram1362_right := by decide +kernel

private def box27686_17_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1362_left.bind (run row27686Orientation.signs 32 0x21b66175b2817621b19882a761a5b184b2a38193b1839173a653769263529840b398917492a39783a273827352738073637287a1874184a0a9409840849381932173807391439043769287a18741403184a092a032709840974043a784938193a9839783a273807391439043a37143717031))).map Grid.toRows)
private def box27686_17_gram1363_run0 : Option (Grid 12) := box27686_17_gram1363_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1363_run0_eq : (box27686_17_gram1362_left.bind (run row27686Orientation.signs 32 0x21b66175b2817621b19882a761a5b184b2a38193b1839173a653769263529840b398917492a39783a273827352738073637287a1874184a0a9409840849381932173807391439043769287a18741403184a092a032709840974043a784938193a9839783a273807391439043a37143717031)) = box27686_17_gram1363_run0 := by decide +kernel

private def box27686_17_gram1363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1363_run0.bind (run row27686Orientation.signs 25 0x21b66175b2817621b19882a761a5b184b2a38193b1839173a653769263529840b398917492a39783a2738273527380736372))).map Grid.toRows)
private def box27686_17_gram1363_run32 : Option (Grid 12) := box27686_17_gram1363_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1363_run32_eq : (box27686_17_gram1363_run0.bind (run row27686Orientation.signs 25 0x21b66175b2817621b19882a761a5b184b2a38193b1839173a653769263529840b398917492a39783a2738273527380736372)) = box27686_17_gram1363_run32 := by decide +kernel

private theorem box27686_17_gram1363_run : box27686_17_gram1362_left.bind (run row27686Orientation.signs 57 0x21b66175b2817621b19882a761a5b184b2a38193b1839173a653769263529840b398917492a39783a273827352738073637287a1874184a0a9409840849381932173807391439043769287a18741403184a092a032709840974043a784938193a9839783a273807391439043a37143717031) = box27686_17_gram1363_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x21b66175b2817621b19882a761a5b184b2a38193b1839173a653769263529840b398917492a39783a273827352738073637287a1874184a0a9409840849381932173807391439043769287a18741403184a092a032709840974043a784938193a9839783a273807391439043a37143717031 box27686_17_gram1363_run0_eq (box27686_17_gram1363_run32_eq)

def box27686_17_gram1363 : Tree 12 := .close 57 0x21b66175b2817621b19882a761a5b184b2a38193b1839173a653769263529840b398917492a39783a273827352738073637287a1874184a0a9409840849381932173807391439043769287a18741403184a092a032709840974043a784938193a9839783a273807391439043a37143717031
private theorem box27686_17_gram1363_checked : box27686_17_gram1363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1362_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1363_run (by decide +kernel)

private def box27686_17_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1362_right.bind (run row27686Orientation.signs 32 0xb562b28182a7b597b19752b6b265b1849174819397839173b753b453b562b781b281b5719571874184a0b398b19882a7b1849174b7939783b18382738073b79287a1874192a0a980a94098409740b398849381939783a27352732173807398439143904387a1403184a0327043a732a78193a07380739143a371537143717031))).map Grid.toRows)
private def box27686_17_gram1364_run0 : Option (Grid 12) := box27686_17_gram1364_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1364_run0_eq : (box27686_17_gram1362_right.bind (run row27686Orientation.signs 32 0xb562b28182a7b597b19752b6b265b1849174819397839173b753b453b562b781b281b5719571874184a0b398b19882a7b1849174b7939783b18382738073b79287a1874192a0a980a94098409740b398849381939783a27352732173807398439143904387a1403184a0327043a732a78193a07380739143a371537143717031)) = box27686_17_gram1364_run0 := by decide +kernel

private def box27686_17_gram1364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1364_run0.bind (run row27686Orientation.signs 32 0xb562b28182a7b597b19752b6b265b1849174819397839173b753b453b562b781b281b5719571874184a0b398b19882a7b1849174b7939783b18382738073b792))).map Grid.toRows)
private def box27686_17_gram1364_run32 : Option (Grid 12) := box27686_17_gram1364_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1364_run32_eq : (box27686_17_gram1364_run0.bind (run row27686Orientation.signs 32 0xb562b28182a7b597b19752b6b265b1849174819397839173b753b453b562b781b281b5719571874184a0b398b19882a7b1849174b7939783b18382738073b792)) = box27686_17_gram1364_run32 := by decide +kernel

private theorem box27686_17_gram1364_run : box27686_17_gram1362_right.bind (run row27686Orientation.signs 64 0xb562b28182a7b597b19752b6b265b1849174819397839173b753b453b562b781b281b5719571874184a0b398b19882a7b1849174b7939783b18382738073b79287a1874192a0a980a94098409740b398849381939783a27352732173807398439143904387a1403184a0327043a732a78193a07380739143a371537143717031) = box27686_17_gram1364_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb562b28182a7b597b19752b6b265b1849174819397839173b753b453b562b781b281b5719571874184a0b398b19882a7b1849174b7939783b18382738073b79287a1874192a0a980a94098409740b398849381939783a27352732173807398439143904387a1403184a0327043a732a78193a07380739143a371537143717031 box27686_17_gram1364_run0_eq (box27686_17_gram1364_run32_eq)

def box27686_17_gram1364 : Tree 12 := .close 64 0xb562b28182a7b597b19752b6b265b1849174819397839173b753b453b562b781b281b5719571874184a0b398b19882a7b1849174b7939783b18382738073b79287a1874192a0a980a94098409740b398849381939783a27352732173807398439143904387a1403184a0327043a732a78193a07380739143a371537143717031
private theorem box27686_17_gram1364_checked : box27686_17_gram1364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1362_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1364_run (by decide +kernel)

def box27686_17_gram1362 : Tree 12 := .split 16 0x87a1a051503184a08193914354715371984084a743a7807387a175a1a471a371 3 7 (81919266222924) box27686_17_gram1363 box27686_17_gram1364
private theorem box27686_17_gram1362_checked : box27686_17_gram1362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1360_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1362_run box27686_17_gram1362_left_eq box27686_17_gram1362_right_eq box27686_17_gram1363_checked box27686_17_gram1364_checked

def box27686_17_gram1360 : Tree 12 := .split 18 0x81939840849398a084a0a940984080734031327084a787a3a0739143a471a37143717031 1 10 (126464569001375) box27686_17_gram1361 box27686_17_gram1362
private theorem box27686_17_gram1360_checked : box27686_17_gram1360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1359_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1360_run box27686_17_gram1360_left_eq box27686_17_gram1360_right_eq box27686_17_gram1361_checked box27686_17_gram1362_checked

private def box27686_17_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1359_right.bind (run row27686Orientation.signs 7 0x4031327043a787a3a37143717031))).map Grid.toRows)
private def box27686_17_gram1365_run0 : Option (Grid 12) := box27686_17_gram1365_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1365_run0_eq : (box27686_17_gram1359_right.bind (run row27686Orientation.signs 7 0x4031327043a787a3a37143717031)) = box27686_17_gram1365_run0 := by decide +kernel

private theorem box27686_17_gram1365_run : box27686_17_gram1359_right.bind (run row27686Orientation.signs 7 0x4031327043a787a3a37143717031) = box27686_17_gram1365_run0 :=
  box27686_17_gram1365_run0_eq

private def box27686_17_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1365_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1365_left : Option (Grid 12) := box27686_17_gram1365_leftRows.map Grid.ofRows
private theorem box27686_17_gram1365_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1365_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1365_left := by decide +kernel

private def box27686_17_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1365_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1365_right : Option (Grid 12) := box27686_17_gram1365_rightRows.map Grid.ofRows
private theorem box27686_17_gram1365_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1365_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1365_right := by decide +kernel

private def box27686_17_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1365_left.bind (run row27686Orientation.signs 17 0x9840807387a1849381939143403184a0984084a743a7a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1366_run0 : Option (Grid 12) := box27686_17_gram1366_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1366_run0_eq : (box27686_17_gram1365_left.bind (run row27686Orientation.signs 17 0x9840807387a1849381939143403184a0984084a743a7a073807387a175a1a471a371)) = box27686_17_gram1366_run0 := by decide +kernel

private theorem box27686_17_gram1366_run : box27686_17_gram1365_left.bind (run row27686Orientation.signs 17 0x9840807387a1849381939143403184a0984084a743a7a073807387a175a1a471a371) = box27686_17_gram1366_run0 :=
  box27686_17_gram1366_run0_eq

private def box27686_17_gram1366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1366_run0 0 0 3 7 (81919266222924) false).map Grid.toRows)
private def box27686_17_gram1366_left : Option (Grid 12) := box27686_17_gram1366_leftRows.map Grid.ofRows
private theorem box27686_17_gram1366_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1366_run0 0 0 3 7 (81919266222924) false = box27686_17_gram1366_left := by decide +kernel

private def box27686_17_gram1366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1366_run0 0 0 3 7 (81919266222924) true).map Grid.toRows)
private def box27686_17_gram1366_right : Option (Grid 12) := box27686_17_gram1366_rightRows.map Grid.ofRows
private theorem box27686_17_gram1366_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1366_run0 0 0 3 7 (81919266222924) true = box27686_17_gram1366_right := by decide +kernel

private def box27686_17_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1366_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978387a185a1967195718571973186217621984061a59174819397838073a6537692635287a1847192a0a94098409174849381939783a27382735273217380739143637287a1973140313270984043a78193a983a07380737653914390436372a371537143717031))).map Grid.toRows)
private def box27686_17_gram1367_run0 : Option (Grid 12) := box27686_17_gram1367_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1367_run0_eq : (box27686_17_gram1366_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978387a185a1967195718571973186217621984061a59174819397838073a6537692635287a1847192a0a94098409174849381939783a27382735273217380739143637287a1973140313270984043a78193a983a07380737653914390436372a371537143717031)) = box27686_17_gram1367_run0 := by decide +kernel

private def box27686_17_gram1367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1367_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6967586756375978387a185a1967195718571973186217621984061a59174819397838073a6537692635287a18471))).map Grid.toRows)
private def box27686_17_gram1367_run32 : Option (Grid 12) := box27686_17_gram1367_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1367_run32_eq : (box27686_17_gram1367_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6967586756375978387a185a1967195718571973186217621984061a59174819397838073a6537692635287a18471)) = box27686_17_gram1367_run32 := by decide +kernel

private theorem box27686_17_gram1367_run : box27686_17_gram1366_left.bind (run row27686Orientation.signs 59 0x63b996b8b39898b6967586756375978387a185a1967195718571973186217621984061a59174819397838073a6537692635287a1847192a0a94098409174849381939783a27382735273217380739143637287a1973140313270984043a78193a983a07380737653914390436372a371537143717031) = box27686_17_gram1367_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b6967586756375978387a185a1967195718571973186217621984061a59174819397838073a6537692635287a1847192a0a94098409174849381939783a27382735273217380739143637287a1973140313270984043a78193a983a07380737653914390436372a371537143717031 box27686_17_gram1367_run0_eq (box27686_17_gram1367_run32_eq)

def box27686_17_gram1367 : Tree 12 := .close 59 0x63b996b8b39898b6967586756375978387a185a1967195718571973186217621984061a59174819397838073a6537692635287a1847192a0a94098409174849381939783a27382735273217380739143637287a1973140313270984043a78193a983a07380737653914390436372a371537143717031
private theorem box27686_17_gram1367_checked : box27686_17_gram1367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1366_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1367_run (by decide +kernel)

private def box27686_17_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1366_right.bind (run row27686Orientation.signs 32 0x826186b996b886756175819382739671857197318621762182a0984061a5917497838073a65376929672635287a1637292a0a940819397835273217391439043769287a19731403184a092a03270a94043a78193a9839783a273a07380739143a072a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram1368_run0 : Option (Grid 12) := box27686_17_gram1368_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1368_run0_eq : (box27686_17_gram1366_right.bind (run row27686Orientation.signs 32 0x826186b996b886756175819382739671857197318621762182a0984061a5917497838073a65376929672635287a1637292a0a940819397835273217391439043769287a19731403184a092a03270a94043a78193a9839783a273a07380739143a072a3715371437170313270)) = box27686_17_gram1368_run0 := by decide +kernel

private def box27686_17_gram1368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1368_run0.bind (run row27686Orientation.signs 22 0x826186b996b886756175819382739671857197318621762182a0984061a5917497838073a653769296726352))).map Grid.toRows)
private def box27686_17_gram1368_run32 : Option (Grid 12) := box27686_17_gram1368_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1368_run32_eq : (box27686_17_gram1368_run0.bind (run row27686Orientation.signs 22 0x826186b996b886756175819382739671857197318621762182a0984061a5917497838073a653769296726352)) = box27686_17_gram1368_run32 := by decide +kernel

private theorem box27686_17_gram1368_run : box27686_17_gram1366_right.bind (run row27686Orientation.signs 54 0x826186b996b886756175819382739671857197318621762182a0984061a5917497838073a65376929672635287a1637292a0a940819397835273217391439043769287a19731403184a092a03270a94043a78193a9839783a273a07380739143a072a3715371437170313270) = box27686_17_gram1368_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x826186b996b886756175819382739671857197318621762182a0984061a5917497838073a65376929672635287a1637292a0a940819397835273217391439043769287a19731403184a092a03270a94043a78193a9839783a273a07380739143a072a3715371437170313270 box27686_17_gram1368_run0_eq (box27686_17_gram1368_run32_eq)

def box27686_17_gram1368 : Tree 12 := .close 54 0x826186b996b886756175819382739671857197318621762182a0984061a5917497838073a65376929672635287a1637292a0a940819397835273217391439043769287a19731403184a092a03270a94043a78193a9839783a273a07380739143a072a3715371437170313270
private theorem box27686_17_gram1368_checked : box27686_17_gram1368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1366_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1368_run (by decide +kernel)

def box27686_17_gram1366 : Tree 12 := .split 17 0x9840807387a1849381939143403184a0984084a743a7a073807387a175a1a471a371 3 7 (81919266222924) box27686_17_gram1367 box27686_17_gram1368
private theorem box27686_17_gram1366_checked : box27686_17_gram1366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1365_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1366_run box27686_17_gram1366_left_eq box27686_17_gram1366_right_eq box27686_17_gram1367_checked box27686_17_gram1368_checked

private def box27686_17_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1365_right.bind (run row27686Orientation.signs 25 0x7653637298407653637287a184a08193a0515031984084938073914353714031984084a743a787a3807387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1369_run0 : Option (Grid 12) := box27686_17_gram1369_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1369_run0_eq : (box27686_17_gram1365_right.bind (run row27686Orientation.signs 25 0x7653637298407653637287a184a08193a0515031984084938073914353714031984084a743a787a3807387a175a1a471a371)) = box27686_17_gram1369_run0 := by decide +kernel

private theorem box27686_17_gram1369_run : box27686_17_gram1365_right.bind (run row27686Orientation.signs 25 0x7653637298407653637287a184a08193a0515031984084938073914353714031984084a743a787a3807387a175a1a471a371) = box27686_17_gram1369_run0 :=
  box27686_17_gram1369_run0_eq

private def box27686_17_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1369_run0 0 0 3 7 (81919266222924) false).map Grid.toRows)
private def box27686_17_gram1369_left : Option (Grid 12) := box27686_17_gram1369_leftRows.map Grid.ofRows
private theorem box27686_17_gram1369_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1369_run0 0 0 3 7 (81919266222924) false = box27686_17_gram1369_left := by decide +kernel

private def box27686_17_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1369_run0 0 0 3 7 (81919266222924) true).map Grid.toRows)
private def box27686_17_gram1369_right : Option (Grid 12) := box27686_17_gram1369_rightRows.map Grid.ofRows
private theorem box27686_17_gram1369_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1369_run0 0 0 3 7 (81919266222924) true = box27686_17_gram1369_right := by decide +kernel

private def box27686_17_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1369_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a3978387a196719571973186217621a940984082a721a761a584938193a273827321738073a65398439143904376929672635287a1a05197315031403184a092a03270a94043a732a78193a983a27352738073914390436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram1370_run0 : Option (Grid 12) := box27686_17_gram1370_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1370_run0_eq : (box27686_17_gram1369_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a3978387a196719571973186217621a940984082a721a761a584938193a273827321738073a65398439143904376929672635287a1a05197315031403184a092a03270a94043a732a78193a983a27352738073914390436372a072a3715371437170313270)) = box27686_17_gram1370_run0 := by decide +kernel

private def box27686_17_gram1370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1370_run0.bind (run row27686Orientation.signs 23 0x86b996b898b6967598a3978387a196719571973186217621a940984082a721a761a584938193a273827321738073))).map Grid.toRows)
private def box27686_17_gram1370_run32 : Option (Grid 12) := box27686_17_gram1370_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1370_run32_eq : (box27686_17_gram1370_run0.bind (run row27686Orientation.signs 23 0x86b996b898b6967598a3978387a196719571973186217621a940984082a721a761a584938193a273827321738073)) = box27686_17_gram1370_run32 := by decide +kernel

private theorem box27686_17_gram1370_run : box27686_17_gram1369_left.bind (run row27686Orientation.signs 55 0x86b996b898b6967598a3978387a196719571973186217621a940984082a721a761a584938193a273827321738073a65398439143904376929672635287a1a05197315031403184a092a03270a94043a732a78193a983a27352738073914390436372a072a3715371437170313270) = box27686_17_gram1370_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x86b996b898b6967598a3978387a196719571973186217621a940984082a721a761a584938193a273827321738073a65398439143904376929672635287a1a05197315031403184a092a03270a94043a732a78193a983a27352738073914390436372a072a3715371437170313270 box27686_17_gram1370_run0_eq (box27686_17_gram1370_run32_eq)

def box27686_17_gram1370 : Tree 12 := .close 55 0x86b996b898b6967598a3978387a196719571973186217621a940984082a721a761a584938193a273827321738073a65398439143904376929672635287a1a05197315031403184a092a03270a94043a732a78193a983a27352738073914390436372a072a3715371437170313270
private theorem box27686_17_gram1370_checked : box27686_17_gram1370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1369_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1370_run (by decide +kernel)

private def box27686_17_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1369_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586217621984061a5978382738073a6537692635287a19571973184a092a0a94021308193a2735273807391439043327043a732a787a38493a072a371537143717031))).map Grid.toRows)
private def box27686_17_gram1371_run0 : Option (Grid 12) := box27686_17_gram1371_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1371_run0_eq : (box27686_17_gram1369_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586217621984061a5978382738073a6537692635287a19571973184a092a0a94021308193a2735273807391439043327043a732a787a38493a072a371537143717031)) = box27686_17_gram1371_run0 := by decide +kernel

private def box27686_17_gram1371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1371_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563758621))).map Grid.toRows)
private def box27686_17_gram1371_run32 : Option (Grid 12) := box27686_17_gram1371_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1371_run32_eq : (box27686_17_gram1371_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563758621)) = box27686_17_gram1371_run32 := by decide +kernel

private theorem box27686_17_gram1371_run : box27686_17_gram1369_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b69675637586217621984061a5978382738073a6537692635287a19571973184a092a0a94021308193a2735273807391439043327043a732a787a38493a072a371537143717031) = box27686_17_gram1371_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b69675637586217621984061a5978382738073a6537692635287a19571973184a092a0a94021308193a2735273807391439043327043a732a787a38493a072a371537143717031 box27686_17_gram1371_run0_eq (box27686_17_gram1371_run32_eq)

def box27686_17_gram1371 : Tree 12 := .close 39 0x63b996b8b39898b69675637586217621984061a5978382738073a6537692635287a19571973184a092a0a94021308193a2735273807391439043327043a732a787a38493a072a371537143717031
private theorem box27686_17_gram1371_checked : box27686_17_gram1371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1369_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1371_run (by decide +kernel)

def box27686_17_gram1369 : Tree 12 := .split 25 0x7653637298407653637287a184a08193a0515031984084938073914353714031984084a743a787a3807387a175a1a471a371 3 7 (81919266222924) box27686_17_gram1370 box27686_17_gram1371
private theorem box27686_17_gram1369_checked : box27686_17_gram1369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1365_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1369_run box27686_17_gram1369_left_eq box27686_17_gram1369_right_eq box27686_17_gram1370_checked box27686_17_gram1371_checked

def box27686_17_gram1365 : Tree 12 := .split 7 0x4031327043a787a3a37143717031 1 10 (126464569001375) box27686_17_gram1366 box27686_17_gram1369
private theorem box27686_17_gram1365_checked : box27686_17_gram1365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1359_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1365_run box27686_17_gram1365_left_eq box27686_17_gram1365_right_eq box27686_17_gram1366_checked box27686_17_gram1369_checked

def box27686_17_gram1359 : Tree 12 := .split 4 0xa051923050737031 1 7 (-57337508458919) box27686_17_gram1360 box27686_17_gram1365
theorem box27686_17_gram1359_checked : box27686_17_gram1359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1347_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1359_run box27686_17_gram1359_left_eq box27686_17_gram1359_right_eq box27686_17_gram1360_checked box27686_17_gram1365_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
