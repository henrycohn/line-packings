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
private def box27686_30_gram2707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2693_right.bind (run row27686Orientation.signs 10 0x61522130321052732173765375a1547153714371))).map Grid.toRows)
private def box27686_30_gram2707_run0 : Option (Grid 12) := box27686_30_gram2707_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2707_run0_eq : (box27686_30_gram2693_right.bind (run row27686Orientation.signs 10 0x61522130321052732173765375a1547153714371)) = box27686_30_gram2707_run0 := by decide +kernel

private theorem box27686_30_gram2707_run : box27686_30_gram2693_right.bind (run row27686Orientation.signs 10 0x61522130321052732173765375a1547153714371) = box27686_30_gram2707_run0 :=
  box27686_30_gram2707_run0_eq

private def box27686_30_gram2707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2707_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2707_left : Option (Grid 12) := box27686_30_gram2707_leftRows.map Grid.ofRows
private theorem box27686_30_gram2707_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2707_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2707_left := by decide +kernel

private def box27686_30_gram2707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2707_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2707_right : Option (Grid 12) := box27686_30_gram2707_rightRows.map Grid.ofRows
private theorem box27686_30_gram2707_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2707_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2707_right := by decide +kernel

private def box27686_30_gram2708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2707_left.bind (run row27686Orientation.signs 16 0x645064a52173605250314031a62132a043a7a273a0735073a072a37153717031))).map Grid.toRows)
private def box27686_30_gram2708_run0 : Option (Grid 12) := box27686_30_gram2708_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2708_run0_eq : (box27686_30_gram2707_left.bind (run row27686Orientation.signs 16 0x645064a52173605250314031a62132a043a7a273a0735073a072a37153717031)) = box27686_30_gram2708_run0 := by decide +kernel

private theorem box27686_30_gram2708_run : box27686_30_gram2707_left.bind (run row27686Orientation.signs 16 0x645064a52173605250314031a62132a043a7a273a0735073a072a37153717031) = box27686_30_gram2708_run0 :=
  box27686_30_gram2708_run0_eq

private def box27686_30_gram2708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2708_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2708_left : Option (Grid 12) := box27686_30_gram2708_leftRows.map Grid.ofRows
private theorem box27686_30_gram2708_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2708_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2708_left := by decide +kernel

private def box27686_30_gram2708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2708_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2708_right : Option (Grid 12) := box27686_30_gram2708_rightRows.map Grid.ofRows
private theorem box27686_30_gram2708_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2708_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2708_right := by decide +kernel

private def box27686_30_gram2709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2708_left.bind (run row27686Orientation.signs 14 0x6175b384762184a7217387a1321021739541321087a32173a4713210))).map Grid.toRows)
private def box27686_30_gram2709_run0 : Option (Grid 12) := box27686_30_gram2709_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2709_run0_eq : (box27686_30_gram2708_left.bind (run row27686Orientation.signs 14 0x6175b384762184a7217387a1321021739541321087a32173a4713210)) = box27686_30_gram2709_run0 := by decide +kernel

private theorem box27686_30_gram2709_run : box27686_30_gram2708_left.bind (run row27686Orientation.signs 14 0x6175b384762184a7217387a1321021739541321087a32173a4713210) = box27686_30_gram2709_run0 :=
  box27686_30_gram2709_run0_eq

private def box27686_30_gram2709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2709_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2709_left : Option (Grid 12) := box27686_30_gram2709_leftRows.map Grid.ofRows
private theorem box27686_30_gram2709_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2709_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2709_left := by decide +kernel

private def box27686_30_gram2709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2709_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2709_right : Option (Grid 12) := box27686_30_gram2709_rightRows.map Grid.ofRows
private theorem box27686_30_gram2709_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2709_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2709_right := by decide +kernel

private def box27686_30_gram2710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2709_left.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b6617582a39671867182719731762182a09840321084a781a7617587a380a32173a07380739143904375a1a371437170317621))).map Grid.toRows)
private def box27686_30_gram2710_run0 : Option (Grid 12) := box27686_30_gram2710_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2710_run0_eq : (box27686_30_gram2709_left.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b6617582a39671867182719731762182a09840321084a781a7617587a380a32173a07380739143904375a1a371437170317621)) = box27686_30_gram2710_run0 := by decide +kernel

private theorem box27686_30_gram2710_run : box27686_30_gram2709_left.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b6617582a39671867182719731762182a09840321084a781a7617587a380a32173a07380739143904375a1a371437170317621) = box27686_30_gram2710_run0 :=
  box27686_30_gram2710_run0_eq

def box27686_30_gram2710 : Tree 12 := .close 31 0x81628132826186b996b898b6617582a39671867182719731762182a09840321084a781a7617587a380a32173a07380739143904375a1a371437170317621
private theorem box27686_30_gram2710_checked : box27686_30_gram2710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2709_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2710_run (by decide +kernel)

private def box27686_30_gram2711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2709_right.bind (run row27686Orientation.signs 32 0xb265b593b28382735273954382a1b571b3715371321043a7b1766175b794b184957487a384a3b193217397539543914375a1b781a4715471a371537143717621))).map Grid.toRows)
private def box27686_30_gram2711_run0 : Option (Grid 12) := box27686_30_gram2711_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2711_run0_eq : (box27686_30_gram2709_right.bind (run row27686Orientation.signs 32 0xb265b593b28382735273954382a1b571b3715371321043a7b1766175b794b184957487a384a3b193217397539543914375a1b781a4715471a371537143717621)) = box27686_30_gram2711_run0 := by decide +kernel

private theorem box27686_30_gram2711_run : box27686_30_gram2709_right.bind (run row27686Orientation.signs 32 0xb265b593b28382735273954382a1b571b3715371321043a7b1766175b794b184957487a384a3b193217397539543914375a1b781a4715471a371537143717621) = box27686_30_gram2711_run0 :=
  box27686_30_gram2711_run0_eq

def box27686_30_gram2711 : Tree 12 := .close 32 0xb265b593b28382735273954382a1b571b3715371321043a7b1766175b794b184957487a384a3b193217397539543914375a1b781a4715471a371537143717621
private theorem box27686_30_gram2711_checked : box27686_30_gram2711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2709_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2711_run (by decide +kernel)

def box27686_30_gram2709 : Tree 12 := .split 14 0x6175b384762184a7217387a1321021739541321087a32173a4713210 1 7 (-35352679045231) box27686_30_gram2710 box27686_30_gram2711
private theorem box27686_30_gram2709_checked : box27686_30_gram2709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2708_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2709_run box27686_30_gram2709_left_eq box27686_30_gram2709_right_eq box27686_30_gram2710_checked box27686_30_gram2711_checked

private def box27686_30_gram2712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2708_right.bind (run row27686Orientation.signs 32 0xb265b573b273b562b781b281b7617621b340b176b1756175b764b264b064b193b083827352732173b34232a0b49042a76475b265b06590a3b593b083a27382a1b571647176216175b384b781762132a0a94084a7b794957490a3b493b1939753605287a1a051954197315031b384b18452734273817321738073914353715341403132a0a94084a743a787a387a175a154a1a471a371a031))).map Grid.toRows)
private def box27686_30_gram2712_run0 : Option (Grid 12) := box27686_30_gram2712_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2712_run0_eq : (box27686_30_gram2708_right.bind (run row27686Orientation.signs 32 0xb265b573b273b562b781b281b7617621b340b176b1756175b764b264b064b193b083827352732173b34232a0b49042a76475b265b06590a3b593b083a27382a1b571647176216175b384b781762132a0a94084a7b794957490a3b493b1939753605287a1a051954197315031b384b18452734273817321738073914353715341403132a0a94084a743a787a387a175a154a1a471a371a031)) = box27686_30_gram2712_run0 := by decide +kernel

private def box27686_30_gram2712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2712_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b562b781b281b7617621b340b176b1756175b764b264b064b193b083827352732173b34232a0b49042a76475b265b06590a3b593b083a27382a1b571647176216175b384b781762132a0a94084a7b7949574))).map Grid.toRows)
private def box27686_30_gram2712_run32 : Option (Grid 12) := box27686_30_gram2712_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2712_run32_eq : (box27686_30_gram2712_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b562b781b281b7617621b340b176b1756175b764b264b064b193b083827352732173b34232a0b49042a76475b265b06590a3b593b083a27382a1b571647176216175b384b781762132a0a94084a7b7949574)) = box27686_30_gram2712_run32 := by decide +kernel

private def box27686_30_gram2712_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2712_run32.bind (run row27686Orientation.signs 12 0xb265b573b273b562b781b281b7617621b340b176b1756175))).map Grid.toRows)
private def box27686_30_gram2712_run64 : Option (Grid 12) := box27686_30_gram2712_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2712_run64_eq : (box27686_30_gram2712_run32.bind (run row27686Orientation.signs 12 0xb265b573b273b562b781b281b7617621b340b176b1756175)) = box27686_30_gram2712_run64 := by decide +kernel

private theorem box27686_30_gram2712_run : box27686_30_gram2708_right.bind (run row27686Orientation.signs 76 0xb265b573b273b562b781b281b7617621b340b176b1756175b764b264b064b193b083827352732173b34232a0b49042a76475b265b06590a3b593b083a27382a1b571647176216175b384b781762132a0a94084a7b794957490a3b493b1939753605287a1a051954197315031b384b18452734273817321738073914353715341403132a0a94084a743a787a387a175a154a1a471a371a031) = box27686_30_gram2712_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb265b573b273b562b781b281b7617621b340b176b1756175b764b264b064b193b083827352732173b34232a0b49042a76475b265b06590a3b593b083a27382a1b571647176216175b384b781762132a0a94084a7b794957490a3b493b1939753605287a1a051954197315031b384b18452734273817321738073914353715341403132a0a94084a743a787a387a175a154a1a471a371a031 box27686_30_gram2712_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb265b573b273b562b781b281b7617621b340b176b1756175b764b264b064b193b083827352732173b34232a0b49042a76475b265b06590a3b593b083a27382a1b571647176216175b384b781762132a0a94084a7b7949574 box27686_30_gram2712_run32_eq (box27686_30_gram2712_run64_eq))

def box27686_30_gram2712 : Tree 12 := .close 76 0xb265b573b273b562b781b281b7617621b340b176b1756175b764b264b064b193b083827352732173b34232a0b49042a76475b265b06590a3b593b083a27382a1b571647176216175b384b781762132a0a94084a7b794957490a3b493b1939753605287a1a051954197315031b384b18452734273817321738073914353715341403132a0a94084a743a787a387a175a154a1a471a371a031
private theorem box27686_30_gram2712_checked : box27686_30_gram2712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2708_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2712_run (by decide +kernel)

def box27686_30_gram2708 : Tree 12 := .split 16 0x645064a52173605250314031a62132a043a7a273a0735073a072a37153717031 1 10 (136536296550634) box27686_30_gram2709 box27686_30_gram2712
private theorem box27686_30_gram2708_checked : box27686_30_gram2708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2707_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2708_run box27686_30_gram2708_left_eq box27686_30_gram2708_right_eq box27686_30_gram2709_checked box27686_30_gram2712_checked

private def box27686_30_gram2713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2707_right.bind (run row27686Orientation.signs 6 0x403143a7a072a37143717031))).map Grid.toRows)
private def box27686_30_gram2713_run0 : Option (Grid 12) := box27686_30_gram2713_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2713_run0_eq : (box27686_30_gram2707_right.bind (run row27686Orientation.signs 6 0x403143a7a072a37143717031)) = box27686_30_gram2713_run0 := by decide +kernel

private theorem box27686_30_gram2713_run : box27686_30_gram2707_right.bind (run row27686Orientation.signs 6 0x403143a7a072a37143717031) = box27686_30_gram2713_run0 :=
  box27686_30_gram2713_run0_eq

private def box27686_30_gram2713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2713_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2713_left : Option (Grid 12) := box27686_30_gram2713_leftRows.map Grid.ofRows
private theorem box27686_30_gram2713_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2713_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2713_left := by decide +kernel

private def box27686_30_gram2713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2713_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2713_right : Option (Grid 12) := box27686_30_gram2713_rightRows.map Grid.ofRows
private theorem box27686_30_gram2713_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2713_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2713_right := by decide +kernel

private def box27686_30_gram2714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2713_left.bind (run row27686Orientation.signs 18 0x82736175b384762132a084a7a2732173954132a087a3a273a07387a175a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2714_run0 : Option (Grid 12) := box27686_30_gram2714_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2714_run0_eq : (box27686_30_gram2713_left.bind (run row27686Orientation.signs 18 0x82736175b384762132a084a7a2732173954132a087a3a273a07387a175a182a1a471a371)) = box27686_30_gram2714_run0 := by decide +kernel

private theorem box27686_30_gram2714_run : box27686_30_gram2713_left.bind (run row27686Orientation.signs 18 0x82736175b384762132a084a7a2732173954132a087a3a273a07387a175a182a1a471a371) = box27686_30_gram2714_run0 :=
  box27686_30_gram2714_run0_eq

private def box27686_30_gram2714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2714_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2714_left : Option (Grid 12) := box27686_30_gram2714_leftRows.map Grid.ofRows
private theorem box27686_30_gram2714_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2714_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2714_left := by decide +kernel

private def box27686_30_gram2714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2714_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2714_right : Option (Grid 12) := box27686_30_gram2714_rightRows.map Grid.ofRows
private theorem box27686_30_gram2714_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2714_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2714_right := by decide +kernel

private def box27686_30_gram2715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2714_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a3a2732173a07391439043a07275a1a371437170317621))).map Grid.toRows)
private def box27686_30_gram2715_run0 : Option (Grid 12) := box27686_30_gram2715_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2715_run0_eq : (box27686_30_gram2714_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a3a2732173a07391439043a07275a1a371437170317621)) = box27686_30_gram2715_run0 := by decide +kernel

private theorem box27686_30_gram2715_run : box27686_30_gram2714_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a3a2732173a07391439043a07275a1a371437170317621) = box27686_30_gram2715_run0 :=
  box27686_30_gram2715_run0_eq

def box27686_30_gram2715 : Tree 12 := .close 28 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a3a2732173a07391439043a07275a1a371437170317621
private theorem box27686_30_gram2715_checked : box27686_30_gram2715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2714_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2715_run (by decide +kernel)

private def box27686_30_gram2716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2714_right.bind (run row27686Orientation.signs 32 0xb265b593b2838273527382a1b571b3715371954132a0b1766175b794b18487a384a3b193a273975395439143a07275a1b781a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_30_gram2716_run0 : Option (Grid 12) := box27686_30_gram2716_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2716_run0_eq : (box27686_30_gram2714_right.bind (run row27686Orientation.signs 32 0xb265b593b2838273527382a1b571b3715371954132a0b1766175b794b18487a384a3b193a273975395439143a07275a1b781a4715471a3715371437170317621)) = box27686_30_gram2716_run0 := by decide +kernel

private theorem box27686_30_gram2716_run : box27686_30_gram2714_right.bind (run row27686Orientation.signs 32 0xb265b593b2838273527382a1b571b3715371954132a0b1766175b794b18487a384a3b193a273975395439143a07275a1b781a4715471a3715371437170317621) = box27686_30_gram2716_run0 :=
  box27686_30_gram2716_run0_eq

def box27686_30_gram2716 : Tree 12 := .close 32 0xb265b593b2838273527382a1b571b3715371954132a0b1766175b794b18487a384a3b193a273975395439143a07275a1b781a4715471a3715371437170317621
private theorem box27686_30_gram2716_checked : box27686_30_gram2716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2714_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2716_run (by decide +kernel)

def box27686_30_gram2714 : Tree 12 := .split 18 0x82736175b384762132a084a7a2732173954132a087a3a273a07387a175a182a1a471a371 1 7 (-35352679045231) box27686_30_gram2715 box27686_30_gram2716
private theorem box27686_30_gram2714_checked : box27686_30_gram2714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2713_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2714_run box27686_30_gram2714_left_eq box27686_30_gram2714_right_eq box27686_30_gram2715_checked box27686_30_gram2716_checked

private def box27686_30_gram2717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2713_right.bind (run row27686Orientation.signs 32 0xb78161a56175b193a62176216175b3842173762132a084a761a5b18487a1b794a2738173217387a1a051954197315031a62132a084a7a273817321735073914387a1534132a043a787a3a27375a154a1a471a371a031))).map Grid.toRows)
private def box27686_30_gram2717_run0 : Option (Grid 12) := box27686_30_gram2717_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2717_run0_eq : (box27686_30_gram2713_right.bind (run row27686Orientation.signs 32 0xb78161a56175b193a62176216175b3842173762132a084a761a5b18487a1b794a2738173217387a1a051954197315031a62132a084a7a273817321735073914387a1534132a043a787a3a27375a154a1a471a371a031)) = box27686_30_gram2717_run0 := by decide +kernel

private def box27686_30_gram2717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2717_run0.bind (run row27686Orientation.signs 11 0xb78161a56175b193a62176216175b3842173762132a0))).map Grid.toRows)
private def box27686_30_gram2717_run32 : Option (Grid 12) := box27686_30_gram2717_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2717_run32_eq : (box27686_30_gram2717_run0.bind (run row27686Orientation.signs 11 0xb78161a56175b193a62176216175b3842173762132a0)) = box27686_30_gram2717_run32 := by decide +kernel

private theorem box27686_30_gram2717_run : box27686_30_gram2713_right.bind (run row27686Orientation.signs 43 0xb78161a56175b193a62176216175b3842173762132a084a761a5b18487a1b794a2738173217387a1a051954197315031a62132a084a7a273817321735073914387a1534132a043a787a3a27375a154a1a471a371a031) = box27686_30_gram2717_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb78161a56175b193a62176216175b3842173762132a084a761a5b18487a1b794a2738173217387a1a051954197315031a62132a084a7a273817321735073914387a1534132a043a787a3a27375a154a1a471a371a031 box27686_30_gram2717_run0_eq (box27686_30_gram2717_run32_eq)

private def box27686_30_gram2717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2717_run32 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2717_left : Option (Grid 12) := box27686_30_gram2717_leftRows.map Grid.ofRows
private theorem box27686_30_gram2717_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2717_run32 0 0 1 7 (-35352679045231) false = box27686_30_gram2717_left := by decide +kernel

private def box27686_30_gram2717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2717_run32 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2717_right : Option (Grid 12) := box27686_30_gram2717_rightRows.map Grid.ofRows
private theorem box27686_30_gram2717_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2717_run32 0 0 1 7 (-35352679045231) true = box27686_30_gram2717_right := by decide +kernel

private def box27686_30_gram2718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2717_left.bind (run row27686Orientation.signs 32 0xb265b283b573827387b1b781b571b3715371b761762132a0b176b1756175b794b18487a3b493b193a27352732173a0739143a07275a1b781b571a3714371973170317621))).map Grid.toRows)
private def box27686_30_gram2718_run0 : Option (Grid 12) := box27686_30_gram2718_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2718_run0_eq : (box27686_30_gram2717_left.bind (run row27686Orientation.signs 32 0xb265b283b573827387b1b781b571b3715371b761762132a0b176b1756175b794b18487a3b493b193a27352732173a0739143a07275a1b781b571a3714371973170317621)) = box27686_30_gram2718_run0 := by decide +kernel

private def box27686_30_gram2718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2718_run0.bind (run row27686Orientation.signs 2 0xb265b283))).map Grid.toRows)
private def box27686_30_gram2718_run32 : Option (Grid 12) := box27686_30_gram2718_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2718_run32_eq : (box27686_30_gram2718_run0.bind (run row27686Orientation.signs 2 0xb265b283)) = box27686_30_gram2718_run32 := by decide +kernel

private theorem box27686_30_gram2718_run : box27686_30_gram2717_left.bind (run row27686Orientation.signs 34 0xb265b283b573827387b1b781b571b3715371b761762132a0b176b1756175b794b18487a3b493b193a27352732173a0739143a07275a1b781b571a3714371973170317621) = box27686_30_gram2718_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb265b283b573827387b1b781b571b3715371b761762132a0b176b1756175b794b18487a3b493b193a27352732173a0739143a07275a1b781b571a3714371973170317621 box27686_30_gram2718_run0_eq (box27686_30_gram2718_run32_eq)

def box27686_30_gram2718 : Tree 12 := .close 34 0xb265b283b573827387b1b781b571b3715371b761762132a0b176b1756175b794b18487a3b493b193a27352732173a0739143a07275a1b781b571a3714371973170317621
private theorem box27686_30_gram2718_checked : box27686_30_gram2718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2717_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2718_run (by decide +kernel)

private def box27686_30_gram2719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2717_right.bind (run row27686Orientation.signs 30 0xb732b781b371b761b261b731b32132a021a7b1766175b265b79487a3b593b193a27352738173975395439143a0725471a37153714371754170317621))).map Grid.toRows)
private def box27686_30_gram2719_run0 : Option (Grid 12) := box27686_30_gram2719_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2719_run0_eq : (box27686_30_gram2717_right.bind (run row27686Orientation.signs 30 0xb732b781b371b761b261b731b32132a021a7b1766175b265b79487a3b593b193a27352738173975395439143a0725471a37153714371754170317621)) = box27686_30_gram2719_run0 := by decide +kernel

private theorem box27686_30_gram2719_run : box27686_30_gram2717_right.bind (run row27686Orientation.signs 30 0xb732b781b371b761b261b731b32132a021a7b1766175b265b79487a3b593b193a27352738173975395439143a0725471a37153714371754170317621) = box27686_30_gram2719_run0 :=
  box27686_30_gram2719_run0_eq

def box27686_30_gram2719 : Tree 12 := .close 30 0xb732b781b371b761b261b731b32132a021a7b1766175b265b79487a3b593b193a27352738173975395439143a0725471a37153714371754170317621
private theorem box27686_30_gram2719_checked : box27686_30_gram2719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2717_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2719_run (by decide +kernel)

def box27686_30_gram2717 : Tree 12 := .split 43 0xb78161a56175b193a62176216175b3842173762132a084a761a5b18487a1b794a2738173217387a1a051954197315031a62132a084a7a273817321735073914387a1534132a043a787a3a27375a154a1a471a371a031 1 7 (-35352679045231) box27686_30_gram2718 box27686_30_gram2719
private theorem box27686_30_gram2717_checked : box27686_30_gram2717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2713_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2717_run box27686_30_gram2717_left_eq box27686_30_gram2717_right_eq box27686_30_gram2718_checked box27686_30_gram2719_checked

def box27686_30_gram2713 : Tree 12 := .split 6 0x403143a7a072a37143717031 1 10 (136536296550634) box27686_30_gram2714 box27686_30_gram2717
private theorem box27686_30_gram2713_checked : box27686_30_gram2713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2707_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2713_run box27686_30_gram2713_left_eq box27686_30_gram2713_right_eq box27686_30_gram2714_checked box27686_30_gram2717_checked

def box27686_30_gram2707 : Tree 12 := .split 10 0x61522130321052732173765375a1547153714371 3 7 (51137553204794) box27686_30_gram2708 box27686_30_gram2713
theorem box27686_30_gram2707_checked : box27686_30_gram2707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2693_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2707_run box27686_30_gram2707_left_eq box27686_30_gram2707_right_eq box27686_30_gram2708_checked box27686_30_gram2713_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
