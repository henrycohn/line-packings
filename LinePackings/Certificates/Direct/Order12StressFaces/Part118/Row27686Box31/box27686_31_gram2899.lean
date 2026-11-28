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
private def box27686_31_gram2899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2883_right.bind (run row27686Orientation.signs 10 0x61522130321052732173765375a1a47154715371))).map Grid.toRows)
private def box27686_31_gram2899_run0 : Option (Grid 12) := box27686_31_gram2899_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2899_run0_eq : (box27686_31_gram2883_right.bind (run row27686Orientation.signs 10 0x61522130321052732173765375a1a47154715371)) = box27686_31_gram2899_run0 := by decide +kernel

private theorem box27686_31_gram2899_run : box27686_31_gram2883_right.bind (run row27686Orientation.signs 10 0x61522130321052732173765375a1a47154715371) = box27686_31_gram2899_run0 :=
  box27686_31_gram2899_run0_eq

private def box27686_31_gram2899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2899_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2899_left : Option (Grid 12) := box27686_31_gram2899_leftRows.map Grid.ofRows
private theorem box27686_31_gram2899_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2899_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2899_left := by decide +kernel

private def box27686_31_gram2899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2899_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2899_right : Option (Grid 12) := box27686_31_gram2899_rightRows.map Grid.ofRows
private theorem box27686_31_gram2899_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2899_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2899_right := by decide +kernel

private def box27686_31_gram2900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2899_left.bind (run row27686Orientation.signs 22 0x617576214273217332a064a5a273a62132a0a27332a0a273827332a043a742a7a2732173a073a072a3717031))).map Grid.toRows)
private def box27686_31_gram2900_run0 : Option (Grid 12) := box27686_31_gram2900_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2900_run0_eq : (box27686_31_gram2899_left.bind (run row27686Orientation.signs 22 0x617576214273217332a064a5a273a62132a0a27332a0a273827332a043a742a7a2732173a073a072a3717031)) = box27686_31_gram2900_run0 := by decide +kernel

private theorem box27686_31_gram2900_run : box27686_31_gram2899_left.bind (run row27686Orientation.signs 22 0x617576214273217332a064a5a273a62132a0a27332a0a273827332a043a742a7a2732173a073a072a3717031) = box27686_31_gram2900_run0 :=
  box27686_31_gram2900_run0_eq

private def box27686_31_gram2900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2900_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2900_left : Option (Grid 12) := box27686_31_gram2900_leftRows.map Grid.ofRows
private theorem box27686_31_gram2900_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2900_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2900_left := by decide +kernel

private def box27686_31_gram2900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2900_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2900_right : Option (Grid 12) := box27686_31_gram2900_rightRows.map Grid.ofRows
private theorem box27686_31_gram2900_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2900_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2900_right := by decide +kernel

private def box27686_31_gram2901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2900_left.bind (run row27686Orientation.signs 9 0xb3848173954184a787a387a175a154a1a471))).map Grid.toRows)
private def box27686_31_gram2901_run0 : Option (Grid 12) := box27686_31_gram2901_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2901_run0_eq : (box27686_31_gram2900_left.bind (run row27686Orientation.signs 9 0xb3848173954184a787a387a175a154a1a471)) = box27686_31_gram2901_run0 := by decide +kernel

private theorem box27686_31_gram2901_run : box27686_31_gram2900_left.bind (run row27686Orientation.signs 9 0xb3848173954184a787a387a175a154a1a471) = box27686_31_gram2901_run0 :=
  box27686_31_gram2901_run0_eq

private def box27686_31_gram2901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2901_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2901_left : Option (Grid 12) := box27686_31_gram2901_leftRows.map Grid.ofRows
private theorem box27686_31_gram2901_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2901_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2901_left := by decide +kernel

private def box27686_31_gram2901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2901_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2901_right : Option (Grid 12) := box27686_31_gram2901_rightRows.map Grid.ofRows
private theorem box27686_31_gram2901_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2901_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2901_right := by decide +kernel

private def box27686_31_gram2902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2901_left.bind (run row27686Orientation.signs 27 0xb265b593b283b571b371b1766175b794b18482a3a273827387a1b781954197317621321084a787a3b193527321739143a37153714371))).map Grid.toRows)
private def box27686_31_gram2902_run0 : Option (Grid 12) := box27686_31_gram2902_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2902_run0_eq : (box27686_31_gram2901_left.bind (run row27686Orientation.signs 27 0xb265b593b283b571b371b1766175b794b18482a3a273827387a1b781954197317621321084a787a3b193527321739143a37153714371)) = box27686_31_gram2902_run0 := by decide +kernel

private theorem box27686_31_gram2902_run : box27686_31_gram2901_left.bind (run row27686Orientation.signs 27 0xb265b593b283b571b371b1766175b794b18482a3a273827387a1b781954197317621321084a787a3b193527321739143a37153714371) = box27686_31_gram2902_run0 :=
  box27686_31_gram2902_run0_eq

def box27686_31_gram2902 : Tree 12 := .close 27 0xb265b593b283b571b371b1766175b794b18482a3a273827387a1b781954197317621321084a787a3b193527321739143a37153714371
private theorem box27686_31_gram2902_checked : box27686_31_gram2902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2901_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2902_run (by decide +kernel)

private def box27686_31_gram2903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2901_right.bind (run row27686Orientation.signs 32 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram2903_run0 : Option (Grid 12) := box27686_31_gram2903_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2903_run0_eq : (box27686_31_gram2901_right.bind (run row27686Orientation.signs 32 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621)) = box27686_31_gram2903_run0 := by decide +kernel

private def box27686_31_gram2903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2903_run0.bind (run row27686Orientation.signs 3 0xb265b593b283))).map Grid.toRows)
private def box27686_31_gram2903_run32 : Option (Grid 12) := box27686_31_gram2903_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2903_run32_eq : (box27686_31_gram2903_run0.bind (run row27686Orientation.signs 3 0xb265b593b283)) = box27686_31_gram2903_run32 := by decide +kernel

private theorem box27686_31_gram2903_run : box27686_31_gram2901_right.bind (run row27686Orientation.signs 35 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621) = box27686_31_gram2903_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621 box27686_31_gram2903_run0_eq (box27686_31_gram2903_run32_eq)

def box27686_31_gram2903 : Tree 12 := .close 35 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621
private theorem box27686_31_gram2903_checked : box27686_31_gram2903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2901_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2903_run (by decide +kernel)

def box27686_31_gram2901 : Tree 12 := .split 9 0xb3848173954184a787a387a175a154a1a471 1 7 (-35863253350089) box27686_31_gram2902 box27686_31_gram2903
private theorem box27686_31_gram2901_checked : box27686_31_gram2901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2900_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2901_run box27686_31_gram2901_left_eq box27686_31_gram2901_right_eq box27686_31_gram2902_checked box27686_31_gram2903_checked

private def box27686_31_gram2904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2900_right.bind (run row27686Orientation.signs 32 0xb265b283b573b562b281b761b340b176b1756175b764b264b064b193b3426471762132a0b49042a761a56475b265b06590a3b593b083a273827352734273217380736052b571762132a0a940b794b384b1849574b493b193b781954197315031b384b193a2735273817321735073975395439143537195415341a031403132a084a743a7b38487a384a287a175a164a154a182a1a471a371a031a621))).map Grid.toRows)
private def box27686_31_gram2904_run0 : Option (Grid 12) := box27686_31_gram2904_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2904_run0_eq : (box27686_31_gram2900_right.bind (run row27686Orientation.signs 32 0xb265b283b573b562b281b761b340b176b1756175b764b264b064b193b3426471762132a0b49042a761a56475b265b06590a3b593b083a273827352734273217380736052b571762132a0a940b794b384b1849574b493b193b781954197315031b384b193a2735273817321735073975395439143537195415341a031403132a084a743a7b38487a384a287a175a164a154a182a1a471a371a031a621)) = box27686_31_gram2904_run0 := by decide +kernel

private def box27686_31_gram2904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2904_run0.bind (run row27686Orientation.signs 32 0xb265b283b573b562b281b761b340b176b1756175b764b264b064b193b3426471762132a0b49042a761a56475b265b06590a3b593b083a273827352734273217380736052b571762132a0a940b794b384b1849574b493b193b7819541))).map Grid.toRows)
private def box27686_31_gram2904_run32 : Option (Grid 12) := box27686_31_gram2904_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2904_run32_eq : (box27686_31_gram2904_run0.bind (run row27686Orientation.signs 32 0xb265b283b573b562b281b761b340b176b1756175b764b264b064b193b3426471762132a0b49042a761a56475b265b06590a3b593b083a273827352734273217380736052b571762132a0a940b794b384b1849574b493b193b7819541)) = box27686_31_gram2904_run32 := by decide +kernel

private def box27686_31_gram2904_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2904_run32.bind (run row27686Orientation.signs 14 0xb265b283b573b562b281b761b340b176b1756175b764b264b064b193))).map Grid.toRows)
private def box27686_31_gram2904_run64 : Option (Grid 12) := box27686_31_gram2904_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2904_run64_eq : (box27686_31_gram2904_run32.bind (run row27686Orientation.signs 14 0xb265b283b573b562b281b761b340b176b1756175b764b264b064b193)) = box27686_31_gram2904_run64 := by decide +kernel

private theorem box27686_31_gram2904_run : box27686_31_gram2900_right.bind (run row27686Orientation.signs 78 0xb265b283b573b562b281b761b340b176b1756175b764b264b064b193b3426471762132a0b49042a761a56475b265b06590a3b593b083a273827352734273217380736052b571762132a0a940b794b384b1849574b493b193b781954197315031b384b193a2735273817321735073975395439143537195415341a031403132a084a743a7b38487a384a287a175a164a154a182a1a471a371a031a621) = box27686_31_gram2904_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb265b283b573b562b281b761b340b176b1756175b764b264b064b193b3426471762132a0b49042a761a56475b265b06590a3b593b083a273827352734273217380736052b571762132a0a940b794b384b1849574b493b193b781954197315031b384b193a2735273817321735073975395439143537195415341a031403132a084a743a7b38487a384a287a175a164a154a182a1a471a371a031a621 box27686_31_gram2904_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb265b283b573b562b281b761b340b176b1756175b764b264b064b193b3426471762132a0b49042a761a56475b265b06590a3b593b083a273827352734273217380736052b571762132a0a940b794b384b1849574b493b193b7819541 box27686_31_gram2904_run32_eq (box27686_31_gram2904_run64_eq))

def box27686_31_gram2904 : Tree 12 := .close 78 0xb265b283b573b562b281b761b340b176b1756175b764b264b064b193b3426471762132a0b49042a761a56475b265b06590a3b593b083a273827352734273217380736052b571762132a0a940b794b384b1849574b493b193b781954197315031b384b193a2735273817321735073975395439143537195415341a031403132a084a743a7b38487a384a287a175a164a154a182a1a471a371a031a621
private theorem box27686_31_gram2904_checked : box27686_31_gram2904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2900_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2904_run (by decide +kernel)

def box27686_31_gram2900 : Tree 12 := .split 22 0x617576214273217332a064a5a273a62132a0a27332a0a273827332a043a742a7a2732173a073a072a3717031 1 10 (136869301531349) box27686_31_gram2901 box27686_31_gram2904
private theorem box27686_31_gram2900_checked : box27686_31_gram2900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2899_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2900_run box27686_31_gram2900_left_eq box27686_31_gram2900_right_eq box27686_31_gram2901_checked box27686_31_gram2904_checked

private def box27686_31_gram2905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2899_right.bind (run row27686Orientation.signs 6 0x403143a7a072a37143717031))).map Grid.toRows)
private def box27686_31_gram2905_run0 : Option (Grid 12) := box27686_31_gram2905_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2905_run0_eq : (box27686_31_gram2899_right.bind (run row27686Orientation.signs 6 0x403143a7a072a37143717031)) = box27686_31_gram2905_run0 := by decide +kernel

private theorem box27686_31_gram2905_run : box27686_31_gram2899_right.bind (run row27686Orientation.signs 6 0x403143a7a072a37143717031) = box27686_31_gram2905_run0 :=
  box27686_31_gram2905_run0_eq

private def box27686_31_gram2905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2905_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2905_left : Option (Grid 12) := box27686_31_gram2905_leftRows.map Grid.ofRows
private theorem box27686_31_gram2905_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2905_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2905_left := by decide +kernel

private def box27686_31_gram2905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2905_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2905_right : Option (Grid 12) := box27686_31_gram2905_rightRows.map Grid.ofRows
private theorem box27686_31_gram2905_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2905_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2905_right := by decide +kernel

private def box27686_31_gram2906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2905_left.bind (run row27686Orientation.signs 22 0x217387a182a132a06175b384a273762132a084a7a27381732173954132a087a3a273a07387a175a154a1a371))).map Grid.toRows)
private def box27686_31_gram2906_run0 : Option (Grid 12) := box27686_31_gram2906_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2906_run0_eq : (box27686_31_gram2905_left.bind (run row27686Orientation.signs 22 0x217387a182a132a06175b384a273762132a084a7a27381732173954132a087a3a273a07387a175a154a1a371)) = box27686_31_gram2906_run0 := by decide +kernel

private theorem box27686_31_gram2906_run : box27686_31_gram2905_left.bind (run row27686Orientation.signs 22 0x217387a182a132a06175b384a273762132a084a7a27381732173954132a087a3a273a07387a175a154a1a371) = box27686_31_gram2906_run0 :=
  box27686_31_gram2906_run0_eq

private def box27686_31_gram2906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2906_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2906_left : Option (Grid 12) := box27686_31_gram2906_leftRows.map Grid.ofRows
private theorem box27686_31_gram2906_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2906_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2906_left := by decide +kernel

private def box27686_31_gram2906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2906_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2906_right : Option (Grid 12) := box27686_31_gram2906_rightRows.map Grid.ofRows
private theorem box27686_31_gram2906_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2906_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2906_right := by decide +kernel

private def box27686_31_gram2907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2906_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5617582a3a27382738173217387a1967186719731a621762132a0984084a781a7617587a380a3a2732173a073807391439043a07275a1a371437170317621))).map Grid.toRows)
private def box27686_31_gram2907_run0 : Option (Grid 12) := box27686_31_gram2907_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2907_run0_eq : (box27686_31_gram2906_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5617582a3a27382738173217387a1967186719731a621762132a0984084a781a7617587a380a3a2732173a073807391439043a07275a1a371437170317621)) = box27686_31_gram2907_run0 := by decide +kernel

private def box27686_31_gram2907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2907_run0.bind (run row27686Orientation.signs 4 0x862186b996b898b6))).map Grid.toRows)
private def box27686_31_gram2907_run32 : Option (Grid 12) := box27686_31_gram2907_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2907_run32_eq : (box27686_31_gram2907_run0.bind (run row27686Orientation.signs 4 0x862186b996b898b6)) = box27686_31_gram2907_run32 := by decide +kernel

private theorem box27686_31_gram2907_run : box27686_31_gram2906_left.bind (run row27686Orientation.signs 36 0x862186b996b898b661a5617582a3a27382738173217387a1967186719731a621762132a0984084a781a7617587a380a3a2732173a073807391439043a07275a1a371437170317621) = box27686_31_gram2907_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x862186b996b898b661a5617582a3a27382738173217387a1967186719731a621762132a0984084a781a7617587a380a3a2732173a073807391439043a07275a1a371437170317621 box27686_31_gram2907_run0_eq (box27686_31_gram2907_run32_eq)

def box27686_31_gram2907 : Tree 12 := .close 36 0x862186b996b898b661a5617582a3a27382738173217387a1967186719731a621762132a0984084a781a7617587a380a3a2732173a073807391439043a07275a1a371437170317621
private theorem box27686_31_gram2907_checked : box27686_31_gram2907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2906_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2907_run (by decide +kernel)

private def box27686_31_gram2908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2906_right.bind (run row27686Orientation.signs 30 0xb265b593b28382735273b571b3719541534132a0b1766175b794b18487a384a3b193975395439143a07275a1b781a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram2908_run0 : Option (Grid 12) := box27686_31_gram2908_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2908_run0_eq : (box27686_31_gram2906_right.bind (run row27686Orientation.signs 30 0xb265b593b28382735273b571b3719541534132a0b1766175b794b18487a384a3b193975395439143a07275a1b781a4715471a3715371437170317621)) = box27686_31_gram2908_run0 := by decide +kernel

private theorem box27686_31_gram2908_run : box27686_31_gram2906_right.bind (run row27686Orientation.signs 30 0xb265b593b28382735273b571b3719541534132a0b1766175b794b18487a384a3b193975395439143a07275a1b781a4715471a3715371437170317621) = box27686_31_gram2908_run0 :=
  box27686_31_gram2908_run0_eq

def box27686_31_gram2908 : Tree 12 := .close 30 0xb265b593b28382735273b571b3719541534132a0b1766175b794b18487a384a3b193975395439143a07275a1b781a4715471a3715371437170317621
private theorem box27686_31_gram2908_checked : box27686_31_gram2908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2906_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2908_run (by decide +kernel)

def box27686_31_gram2906 : Tree 12 := .split 22 0x217387a182a132a06175b384a273762132a084a7a27381732173954132a087a3a273a07387a175a154a1a371 1 7 (-35863253350089) box27686_31_gram2907 box27686_31_gram2908
private theorem box27686_31_gram2906_checked : box27686_31_gram2906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2905_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2906_run box27686_31_gram2906_left_eq box27686_31_gram2906_right_eq box27686_31_gram2907_checked box27686_31_gram2908_checked

private def box27686_31_gram2909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2905_right.bind (run row27686Orientation.signs 32 0x6175b384b193217387a1b781762132a084a7b794b384b184b193a27382738173217387a1a05195419731503184a7b38481735073914387a1534132a084a743a787a3a27375a154a1a471a371a031))).map Grid.toRows)
private def box27686_31_gram2909_run0 : Option (Grid 12) := box27686_31_gram2909_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2909_run0_eq : (box27686_31_gram2905_right.bind (run row27686Orientation.signs 32 0x6175b384b193217387a1b781762132a084a7b794b384b184b193a27382738173217387a1a05195419731503184a7b38481735073914387a1534132a084a743a787a3a27375a154a1a471a371a031)) = box27686_31_gram2909_run0 := by decide +kernel

private def box27686_31_gram2909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2909_run0.bind (run row27686Orientation.signs 7 0x6175b384b193217387a1b7817621))).map Grid.toRows)
private def box27686_31_gram2909_run32 : Option (Grid 12) := box27686_31_gram2909_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2909_run32_eq : (box27686_31_gram2909_run0.bind (run row27686Orientation.signs 7 0x6175b384b193217387a1b7817621)) = box27686_31_gram2909_run32 := by decide +kernel

private theorem box27686_31_gram2909_run : box27686_31_gram2905_right.bind (run row27686Orientation.signs 39 0x6175b384b193217387a1b781762132a084a7b794b384b184b193a27382738173217387a1a05195419731503184a7b38481735073914387a1534132a084a743a787a3a27375a154a1a471a371a031) = box27686_31_gram2909_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x6175b384b193217387a1b781762132a084a7b794b384b184b193a27382738173217387a1a05195419731503184a7b38481735073914387a1534132a084a743a787a3a27375a154a1a471a371a031 box27686_31_gram2909_run0_eq (box27686_31_gram2909_run32_eq)

private def box27686_31_gram2909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2909_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2909_left : Option (Grid 12) := box27686_31_gram2909_leftRows.map Grid.ofRows
private theorem box27686_31_gram2909_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2909_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram2909_left := by decide +kernel

private def box27686_31_gram2909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2909_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2909_right : Option (Grid 12) := box27686_31_gram2909_rightRows.map Grid.ofRows
private theorem box27686_31_gram2909_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2909_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram2909_right := by decide +kernel

private def box27686_31_gram2910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2909_left.bind (run row27686Orientation.signs 26 0xb265b573b273b562b781b281b3715371b271b7617621b176b1756175b794b193527381732173914375a1b781b571437197317621))).map Grid.toRows)
private def box27686_31_gram2910_run0 : Option (Grid 12) := box27686_31_gram2910_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2910_run0_eq : (box27686_31_gram2909_left.bind (run row27686Orientation.signs 26 0xb265b573b273b562b781b281b3715371b271b7617621b176b1756175b794b193527381732173914375a1b781b571437197317621)) = box27686_31_gram2910_run0 := by decide +kernel

private theorem box27686_31_gram2910_run : box27686_31_gram2909_left.bind (run row27686Orientation.signs 26 0xb265b573b273b562b781b281b3715371b271b7617621b176b1756175b794b193527381732173914375a1b781b571437197317621) = box27686_31_gram2910_run0 :=
  box27686_31_gram2910_run0_eq

def box27686_31_gram2910 : Tree 12 := .close 26 0xb265b573b273b562b781b281b3715371b271b7617621b176b1756175b794b193527381732173914375a1b781b571437197317621
private theorem box27686_31_gram2910_checked : box27686_31_gram2910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2909_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2910_run (by decide +kernel)

private def box27686_31_gram2911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2909_right.bind (run row27686Orientation.signs 32 0xb732b781b281b371b761b261b73132a021a7b376b1766175b265b794b38487a384a3b593b493b193a27352738173a073975395439143a07287a15471a371637153714371754170317621))).map Grid.toRows)
private def box27686_31_gram2911_run0 : Option (Grid 12) := box27686_31_gram2911_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2911_run0_eq : (box27686_31_gram2909_right.bind (run row27686Orientation.signs 32 0xb732b781b281b371b761b261b73132a021a7b376b1766175b265b794b38487a384a3b593b493b193a27352738173a073975395439143a07287a15471a371637153714371754170317621)) = box27686_31_gram2911_run0 := by decide +kernel

private def box27686_31_gram2911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2911_run0.bind (run row27686Orientation.signs 5 0xb732b781b281b371b761))).map Grid.toRows)
private def box27686_31_gram2911_run32 : Option (Grid 12) := box27686_31_gram2911_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2911_run32_eq : (box27686_31_gram2911_run0.bind (run row27686Orientation.signs 5 0xb732b781b281b371b761)) = box27686_31_gram2911_run32 := by decide +kernel

private theorem box27686_31_gram2911_run : box27686_31_gram2909_right.bind (run row27686Orientation.signs 37 0xb732b781b281b371b761b261b73132a021a7b376b1766175b265b794b38487a384a3b593b493b193a27352738173a073975395439143a07287a15471a371637153714371754170317621) = box27686_31_gram2911_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb732b781b281b371b761b261b73132a021a7b376b1766175b265b794b38487a384a3b593b493b193a27352738173a073975395439143a07287a15471a371637153714371754170317621 box27686_31_gram2911_run0_eq (box27686_31_gram2911_run32_eq)

def box27686_31_gram2911 : Tree 12 := .close 37 0xb732b781b281b371b761b261b73132a021a7b376b1766175b265b794b38487a384a3b593b493b193a27352738173a073975395439143a07287a15471a371637153714371754170317621
private theorem box27686_31_gram2911_checked : box27686_31_gram2911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2909_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2911_run (by decide +kernel)

def box27686_31_gram2909 : Tree 12 := .split 39 0x6175b384b193217387a1b781762132a084a7b794b384b184b193a27382738173217387a1a05195419731503184a7b38481735073914387a1534132a084a743a787a3a27375a154a1a471a371a031 1 7 (-35863253350089) box27686_31_gram2910 box27686_31_gram2911
private theorem box27686_31_gram2909_checked : box27686_31_gram2909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2905_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2909_run box27686_31_gram2909_left_eq box27686_31_gram2909_right_eq box27686_31_gram2910_checked box27686_31_gram2911_checked

def box27686_31_gram2905 : Tree 12 := .split 6 0x403143a7a072a37143717031 1 10 (136869301531349) box27686_31_gram2906 box27686_31_gram2909
private theorem box27686_31_gram2905_checked : box27686_31_gram2905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2899_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2905_run box27686_31_gram2905_left_eq box27686_31_gram2905_right_eq box27686_31_gram2906_checked box27686_31_gram2909_checked

def box27686_31_gram2899 : Tree 12 := .split 10 0x61522130321052732173765375a1a47154715371 3 7 (51527598439919) box27686_31_gram2900 box27686_31_gram2905
theorem box27686_31_gram2899_checked : box27686_31_gram2899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2883_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2899_run box27686_31_gram2899_left_eq box27686_31_gram2899_right_eq box27686_31_gram2900_checked box27686_31_gram2905_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
