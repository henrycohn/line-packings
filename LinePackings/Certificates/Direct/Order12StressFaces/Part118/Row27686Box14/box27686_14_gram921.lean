module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram920_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_14_gram921_run0 : Option (Grid 12) := box27686_14_gram921_run0Rows.map Grid.ofRows
private theorem box27686_14_gram921_run0_eq : (box27686_14_gram920_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_14_gram921_run0 := by decide +kernel

private theorem box27686_14_gram921_run : box27686_14_gram920_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_14_gram921_run0 :=
  box27686_14_gram921_run0_eq

private def box27686_14_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram921_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram921_left : Option (Grid 12) := box27686_14_gram921_leftRows.map Grid.ofRows
private theorem box27686_14_gram921_left_eq : splitChild? row27686Orientation.signs box27686_14_gram921_run0 0 0 3 7 (51003243083561) false = box27686_14_gram921_left := by decide +kernel

private def box27686_14_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram921_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram921_right : Option (Grid 12) := box27686_14_gram921_rightRows.map Grid.ofRows
private theorem box27686_14_gram921_right_eq : splitChild? row27686Orientation.signs box27686_14_gram921_run0 0 0 3 7 (51003243083561) true = box27686_14_gram921_right := by decide +kernel

private def box27686_14_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram921_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_14_gram922_run0 : Option (Grid 12) := box27686_14_gram922_run0Rows.map Grid.ofRows
private theorem box27686_14_gram922_run0_eq : (box27686_14_gram921_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_14_gram922_run0 := by decide +kernel

private theorem box27686_14_gram922_run : box27686_14_gram921_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_14_gram922_run0 :=
  box27686_14_gram922_run0_eq

private def box27686_14_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram922_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram922_left : Option (Grid 12) := box27686_14_gram922_leftRows.map Grid.ofRows
private theorem box27686_14_gram922_left_eq : splitChild? row27686Orientation.signs box27686_14_gram922_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram922_left := by decide +kernel

private def box27686_14_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram922_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram922_right : Option (Grid 12) := box27686_14_gram922_rightRows.map Grid.ofRows
private theorem box27686_14_gram922_right_eq : splitChild? row27686Orientation.signs box27686_14_gram922_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram922_right := by decide +kernel

private def box27686_14_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram922_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7818741b398b19884a7b7949174b19381939783987387a1b398917487938193978398739740914087a384939871a34140313270974087a3914375a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_14_gram923_run0 : Option (Grid 12) := box27686_14_gram923_run0Rows.map Grid.ofRows
private theorem box27686_14_gram923_run0_eq : (box27686_14_gram922_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7818741b398b19884a7b7949174b19381939783987387a1b398917487938193978398739740914087a384939871a34140313270974087a3914375a1a471a3715371437197317031)) = box27686_14_gram923_run0 := by decide +kernel

private def box27686_14_gram923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram923_run0.bind (run row27686Orientation.signs 11 0x52b6b265b2a3b573a2735273ba81b7818741b398b198))).map Grid.toRows)
private def box27686_14_gram923_run32 : Option (Grid 12) := box27686_14_gram923_run32Rows.map Grid.ofRows
private theorem box27686_14_gram923_run32_eq : (box27686_14_gram923_run0.bind (run row27686Orientation.signs 11 0x52b6b265b2a3b573a2735273ba81b7818741b398b198)) = box27686_14_gram923_run32 := by decide +kernel

private theorem box27686_14_gram923_run : box27686_14_gram922_left.bind (run row27686Orientation.signs 43 0x52b6b265b2a3b573a2735273ba81b7818741b398b19884a7b7949174b19381939783987387a1b398917487938193978398739740914087a384939871a34140313270974087a3914375a1a471a3715371437197317031) = box27686_14_gram923_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b265b2a3b573a2735273ba81b7818741b398b19884a7b7949174b19381939783987387a1b398917487938193978398739740914087a384939871a34140313270974087a3914375a1a471a3715371437197317031 box27686_14_gram923_run0_eq (box27686_14_gram923_run32_eq)

def box27686_14_gram923 : Tree 12 := .close 43 0x52b6b265b2a3b573a2735273ba81b7818741b398b19884a7b7949174b19381939783987387a1b398917487938193978398739740914087a384939871a34140313270974087a3914375a1a471a3715371437197317031
private theorem box27686_14_gram923_checked : box27686_14_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram922_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram923_run (by decide +kernel)

private def box27686_14_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram922_right.bind (run row27686Orientation.signs 32 0xb39891748193978387a1903198409140917481939783807387a184718741903198409140917481939783807387a1847190319840917481939783807387a1847198408193807387a18471874198408193847198409140807387a1847187418193984080738471874190318493819398738471874184a0984097409140843087a38493a07380739871a34197314031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_14_gram924_run0 : Option (Grid 12) := box27686_14_gram924_run0Rows.map Grid.ofRows
private theorem box27686_14_gram924_run0_eq : (box27686_14_gram922_right.bind (run row27686Orientation.signs 32 0xb39891748193978387a1903198409140917481939783807387a184718741903198409140917481939783807387a1847190319840917481939783807387a1847198408193807387a18471874198408193847198409140807387a1847187418193984080738471874190318493819398738471874184a0984097409140843087a38493a07380739871a34197314031327087a39143a471a37143717031)) = box27686_14_gram924_run0 := by decide +kernel

private def box27686_14_gram924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram924_run0.bind (run row27686Orientation.signs 32 0xb39891748193978387a1903198409140917481939783807387a184718741903198409140917481939783807387a1847190319840917481939783807387a1847198408193807387a18471874198408193847198409140807387a18471))).map Grid.toRows)
private def box27686_14_gram924_run32 : Option (Grid 12) := box27686_14_gram924_run32Rows.map Grid.ofRows
private theorem box27686_14_gram924_run32_eq : (box27686_14_gram924_run0.bind (run row27686Orientation.signs 32 0xb39891748193978387a1903198409140917481939783807387a184718741903198409140917481939783807387a1847190319840917481939783807387a1847198408193807387a18471874198408193847198409140807387a18471)) = box27686_14_gram924_run32 := by decide +kernel

private def box27686_14_gram924_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram924_run32.bind (run row27686Orientation.signs 14 0xb39891748193978387a1903198409140917481939783807387a18471))).map Grid.toRows)
private def box27686_14_gram924_run64 : Option (Grid 12) := box27686_14_gram924_run64Rows.map Grid.ofRows
private theorem box27686_14_gram924_run64_eq : (box27686_14_gram924_run32.bind (run row27686Orientation.signs 14 0xb39891748193978387a1903198409140917481939783807387a18471)) = box27686_14_gram924_run64 := by decide +kernel

private theorem box27686_14_gram924_run : box27686_14_gram922_right.bind (run row27686Orientation.signs 78 0xb39891748193978387a1903198409140917481939783807387a184718741903198409140917481939783807387a1847190319840917481939783807387a1847198408193807387a18471874198408193847198409140807387a1847187418193984080738471874190318493819398738471874184a0984097409140843087a38493a07380739871a34197314031327087a39143a471a37143717031) = box27686_14_gram924_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb39891748193978387a1903198409140917481939783807387a184718741903198409140917481939783807387a1847190319840917481939783807387a1847198408193807387a18471874198408193847198409140807387a1847187418193984080738471874190318493819398738471874184a0984097409140843087a38493a07380739871a34197314031327087a39143a471a37143717031 box27686_14_gram924_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb39891748193978387a1903198409140917481939783807387a184718741903198409140917481939783807387a1847190319840917481939783807387a1847198408193807387a18471874198408193847198409140807387a18471 box27686_14_gram924_run32_eq (box27686_14_gram924_run64_eq))

private def box27686_14_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram924_run64 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram924_left : Option (Grid 12) := box27686_14_gram924_leftRows.map Grid.ofRows
private theorem box27686_14_gram924_left_eq : splitChild? row27686Orientation.signs box27686_14_gram924_run64 0 0 1 10 (125440880142127) false = box27686_14_gram924_left := by decide +kernel

private def box27686_14_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram924_run64 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram924_right : Option (Grid 12) := box27686_14_gram924_rightRows.map Grid.ofRows
private theorem box27686_14_gram924_right_eq : splitChild? row27686Orientation.signs box27686_14_gram924_run64 0 0 1 10 (125440880142127) true = box27686_14_gram924_right := by decide +kernel

private def box27686_14_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram924_left.bind (run row27686Orientation.signs 12 0x807387a1809181909180981081a791749783807387a18741))).map Grid.toRows)
private def box27686_14_gram925_run0 : Option (Grid 12) := box27686_14_gram925_run0Rows.map Grid.ofRows
private theorem box27686_14_gram925_run0_eq : (box27686_14_gram924_left.bind (run row27686Orientation.signs 12 0x807387a1809181909180981081a791749783807387a18741)) = box27686_14_gram925_run0 := by decide +kernel

private theorem box27686_14_gram925_run : box27686_14_gram924_left.bind (run row27686Orientation.signs 12 0x807387a1809181909180981081a791749783807387a18741) = box27686_14_gram925_run0 :=
  box27686_14_gram925_run0_eq

def box27686_14_gram925 : Tree 12 := .close 12 0x807387a1809181909180981081a791749783807387a18741
private theorem box27686_14_gram925_checked : box27686_14_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram924_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram925_run (by decide +kernel)

private def box27686_14_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram924_right.bind (run row27686Orientation.signs 32 0x52b3b573b273b753b792b562b352b532b39852b6b26598a3b2a392a3b573a2735273ba81b7815371a34192a0a940b398b198b794917498a3b1938193a9839783a07387a175a1a471a341a9409140))).map Grid.toRows)
private def box27686_14_gram926_run0 : Option (Grid 12) := box27686_14_gram926_run0Rows.map Grid.ofRows
private theorem box27686_14_gram926_run0_eq : (box27686_14_gram924_right.bind (run row27686Orientation.signs 32 0x52b3b573b273b753b792b562b352b532b39852b6b26598a3b2a392a3b573a2735273ba81b7815371a34192a0a940b398b198b794917498a3b1938193a9839783a07387a175a1a471a341a9409140)) = box27686_14_gram926_run0 := by decide +kernel

private def box27686_14_gram926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram926_run0.bind (run row27686Orientation.signs 7 0x52b3b573b273b753b792b562b352))).map Grid.toRows)
private def box27686_14_gram926_run32 : Option (Grid 12) := box27686_14_gram926_run32Rows.map Grid.ofRows
private theorem box27686_14_gram926_run32_eq : (box27686_14_gram926_run0.bind (run row27686Orientation.signs 7 0x52b3b573b273b753b792b562b352)) = box27686_14_gram926_run32 := by decide +kernel

private theorem box27686_14_gram926_run : box27686_14_gram924_right.bind (run row27686Orientation.signs 39 0x52b3b573b273b753b792b562b352b532b39852b6b26598a3b2a392a3b573a2735273ba81b7815371a34192a0a940b398b198b794917498a3b1938193a9839783a07387a175a1a471a341a9409140) = box27686_14_gram926_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b3b573b273b753b792b562b352b532b39852b6b26598a3b2a392a3b573a2735273ba81b7815371a34192a0a940b398b198b794917498a3b1938193a9839783a07387a175a1a471a341a9409140 box27686_14_gram926_run0_eq (box27686_14_gram926_run32_eq)

def box27686_14_gram926 : Tree 12 := .close 39 0x52b3b573b273b753b792b562b352b532b39852b6b26598a3b2a392a3b573a2735273ba81b7815371a34192a0a940b398b198b794917498a3b1938193a9839783a07387a175a1a471a341a9409140
private theorem box27686_14_gram926_checked : box27686_14_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram924_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram926_run (by decide +kernel)

def box27686_14_gram924 : Tree 12 := .split 78 0xb39891748193978387a1903198409140917481939783807387a184718741903198409140917481939783807387a1847190319840917481939783807387a1847198408193807387a18471874198408193847198409140807387a1847187418193984080738471874190318493819398738471874184a0984097409140843087a38493a07380739871a34197314031327087a39143a471a37143717031 1 10 (125440880142127) box27686_14_gram925 box27686_14_gram926
private theorem box27686_14_gram924_checked : box27686_14_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram922_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram924_run box27686_14_gram924_left_eq box27686_14_gram924_right_eq box27686_14_gram925_checked box27686_14_gram926_checked

def box27686_14_gram922 : Tree 12 := .split 3 0x403191434371 1 7 (-79087867400196) box27686_14_gram923 box27686_14_gram924
private theorem box27686_14_gram922_checked : box27686_14_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram921_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram922_run box27686_14_gram922_left_eq box27686_14_gram922_right_eq box27686_14_gram923_checked box27686_14_gram924_checked

private def box27686_14_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram921_right.bind (run row27686Orientation.signs 4 0x9140403191434371))).map Grid.toRows)
private def box27686_14_gram927_run0 : Option (Grid 12) := box27686_14_gram927_run0Rows.map Grid.ofRows
private theorem box27686_14_gram927_run0_eq : (box27686_14_gram921_right.bind (run row27686Orientation.signs 4 0x9140403191434371)) = box27686_14_gram927_run0 := by decide +kernel

private theorem box27686_14_gram927_run : box27686_14_gram921_right.bind (run row27686Orientation.signs 4 0x9140403191434371) = box27686_14_gram927_run0 :=
  box27686_14_gram927_run0_eq

private def box27686_14_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram927_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram927_left : Option (Grid 12) := box27686_14_gram927_leftRows.map Grid.ofRows
private theorem box27686_14_gram927_left_eq : splitChild? row27686Orientation.signs box27686_14_gram927_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram927_left := by decide +kernel

private def box27686_14_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram927_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram927_right : Option (Grid 12) := box27686_14_gram927_rightRows.map Grid.ofRows
private theorem box27686_14_gram927_right_eq : splitChild? row27686Orientation.signs box27686_14_gram927_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram927_right := by decide +kernel

private def box27686_14_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram927_left.bind (run row27686Orientation.signs 32 0x93a8a398987387a1a9409740a08484938193a9839873907380739843847184a0a4909740914097a387a38493a983a07380739871a3414031a940974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_14_gram928_run0 : Option (Grid 12) := box27686_14_gram928_run0Rows.map Grid.ofRows
private theorem box27686_14_gram928_run0_eq : (box27686_14_gram927_left.bind (run row27686Orientation.signs 32 0x93a8a398987387a1a9409740a08484938193a9839873907380739843847184a0a4909740914097a387a38493a983a07380739871a3414031a940974087a3a0739143a471a371437197417031)) = box27686_14_gram928_run0 := by decide +kernel

private def box27686_14_gram928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram928_run0.bind (run row27686Orientation.signs 6 0x93a8a398987387a1a9409740))).map Grid.toRows)
private def box27686_14_gram928_run32 : Option (Grid 12) := box27686_14_gram928_run32Rows.map Grid.ofRows
private theorem box27686_14_gram928_run32_eq : (box27686_14_gram928_run0.bind (run row27686Orientation.signs 6 0x93a8a398987387a1a9409740)) = box27686_14_gram928_run32 := by decide +kernel

private theorem box27686_14_gram928_run : box27686_14_gram927_left.bind (run row27686Orientation.signs 38 0x93a8a398987387a1a9409740a08484938193a9839873907380739843847184a0a4909740914097a387a38493a983a07380739871a3414031a940974087a3a0739143a471a371437197417031) = box27686_14_gram928_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x93a8a398987387a1a9409740a08484938193a9839873907380739843847184a0a4909740914097a387a38493a983a07380739871a3414031a940974087a3a0739143a471a371437197417031 box27686_14_gram928_run0_eq (box27686_14_gram928_run32_eq)

def box27686_14_gram928 : Tree 12 := .close 38 0x93a8a398987387a1a9409740a08484938193a9839873907380739843847184a0a4909740914097a387a38493a983a07380739871a3414031a940974087a3a0739143a471a371437197417031
private theorem box27686_14_gram928_checked : box27686_14_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram927_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram928_run (by decide +kernel)

private def box27686_14_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram927_right.bind (run row27686Orientation.signs 32 0xb753b562b732b781b281b398b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b19884a7b1849174b793b193819397839173807387a19840b3989174819397839173807387a184718741903184a7917481939783987387a18193987387a18793849381939873874198a084a0a9409740914087a3849352732173a073807398715371a34140313270974087a3914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_14_gram929_run0 : Option (Grid 12) := box27686_14_gram929_run0Rows.map Grid.ofRows
private theorem box27686_14_gram929_run0_eq : (box27686_14_gram927_right.bind (run row27686Orientation.signs 32 0xb753b562b732b781b281b398b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b19884a7b1849174b793b193819397839173807387a19840b3989174819397839173807387a184718741903184a7917481939783987387a18193987387a18793849381939873874198a084a0a9409740914087a3849352732173a073807398715371a34140313270974087a3914375a1a471a371437197417031)) = box27686_14_gram929_run0 := by decide +kernel

private def box27686_14_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram929_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b781b281b398b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b19884a7b1849174b793b193819397839173807387a19840b3989174819397839173807387a184718741903184a7917481939783987387a18193))).map Grid.toRows)
private def box27686_14_gram929_run32 : Option (Grid 12) := box27686_14_gram929_run32Rows.map Grid.ofRows
private theorem box27686_14_gram929_run32_eq : (box27686_14_gram929_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b781b281b398b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b19884a7b1849174b793b193819397839173807387a19840b3989174819397839173807387a184718741903184a7917481939783987387a18193)) = box27686_14_gram929_run32 := by decide +kernel

private def box27686_14_gram929_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram929_run32.bind (run row27686Orientation.signs 20 0xb753b562b732b781b281b398b19882a752b6b265b184917481939783b573b2738273917387a1b781))).map Grid.toRows)
private def box27686_14_gram929_run64 : Option (Grid 12) := box27686_14_gram929_run64Rows.map Grid.ofRows
private theorem box27686_14_gram929_run64_eq : (box27686_14_gram929_run32.bind (run row27686Orientation.signs 20 0xb753b562b732b781b281b398b19882a752b6b265b184917481939783b573b2738273917387a1b781)) = box27686_14_gram929_run64 := by decide +kernel

private theorem box27686_14_gram929_run : box27686_14_gram927_right.bind (run row27686Orientation.signs 84 0xb753b562b732b781b281b398b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b19884a7b1849174b793b193819397839173807387a19840b3989174819397839173807387a184718741903184a7917481939783987387a18193987387a18793849381939873874198a084a0a9409740914087a3849352732173a073807398715371a34140313270974087a3914375a1a471a371437197417031) = box27686_14_gram929_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xb753b562b732b781b281b398b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b19884a7b1849174b793b193819397839173807387a19840b3989174819397839173807387a184718741903184a7917481939783987387a18193987387a18793849381939873874198a084a0a9409740914087a3849352732173a073807398715371a34140313270974087a3914375a1a471a371437197417031 box27686_14_gram929_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xb753b562b732b781b281b398b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b19884a7b1849174b793b193819397839173807387a19840b3989174819397839173807387a184718741903184a7917481939783987387a18193 box27686_14_gram929_run32_eq (box27686_14_gram929_run64_eq))

def box27686_14_gram929 : Tree 12 := .close 84 0xb753b562b732b781b281b398b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b19884a7b1849174b793b193819397839173807387a19840b3989174819397839173807387a184718741903184a7917481939783987387a18193987387a18793849381939873874198a084a0a9409740914087a3849352732173a073807398715371a34140313270974087a3914375a1a471a371437197417031
private theorem box27686_14_gram929_checked : box27686_14_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram927_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram929_run (by decide +kernel)

def box27686_14_gram927 : Tree 12 := .split 4 0x9140403191434371 1 7 (-79087867400196) box27686_14_gram928 box27686_14_gram929
private theorem box27686_14_gram927_checked : box27686_14_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram921_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram927_run box27686_14_gram927_left_eq box27686_14_gram927_right_eq box27686_14_gram928_checked box27686_14_gram929_checked

def box27686_14_gram921 : Tree 12 := .split 3 0xa051507375a1 3 7 (51003243083561) box27686_14_gram922 box27686_14_gram927
theorem box27686_14_gram921_checked : box27686_14_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram920_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram921_run box27686_14_gram921_left_eq box27686_14_gram921_right_eq box27686_14_gram922_checked box27686_14_gram927_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
