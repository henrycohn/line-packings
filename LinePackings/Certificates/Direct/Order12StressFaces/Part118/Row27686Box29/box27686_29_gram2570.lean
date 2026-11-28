module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2558_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_29_gram2570_run0 : Option (Grid 12) := box27686_29_gram2570_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2570_run0_eq : (box27686_29_gram2558_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_29_gram2570_run0 := by decide +kernel

private theorem box27686_29_gram2570_run : box27686_29_gram2558_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_29_gram2570_run0 :=
  box27686_29_gram2570_run0_eq

private def box27686_29_gram2570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2570_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2570_left : Option (Grid 12) := box27686_29_gram2570_leftRows.map Grid.ofRows
private theorem box27686_29_gram2570_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2570_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2570_left := by decide +kernel

private def box27686_29_gram2570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2570_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2570_right : Option (Grid 12) := box27686_29_gram2570_rightRows.map Grid.ofRows
private theorem box27686_29_gram2570_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2570_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2570_right := by decide +kernel

private def box27686_29_gram2571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2570_left.bind (run row27686Orientation.signs 10 0x61a5a65376536352527363725371327075a17031))).map Grid.toRows)
private def box27686_29_gram2571_run0 : Option (Grid 12) := box27686_29_gram2571_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2571_run0_eq : (box27686_29_gram2570_left.bind (run row27686Orientation.signs 10 0x61a5a65376536352527363725371327075a17031)) = box27686_29_gram2571_run0 := by decide +kernel

private theorem box27686_29_gram2571_run : box27686_29_gram2570_left.bind (run row27686Orientation.signs 10 0x61a5a65376536352527363725371327075a17031) = box27686_29_gram2571_run0 :=
  box27686_29_gram2571_run0_eq

private def box27686_29_gram2571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2571_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2571_left : Option (Grid 12) := box27686_29_gram2571_leftRows.map Grid.ofRows
private theorem box27686_29_gram2571_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2571_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2571_left := by decide +kernel

private def box27686_29_gram2571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2571_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2571_right : Option (Grid 12) := box27686_29_gram2571_rightRows.map Grid.ofRows
private theorem box27686_29_gram2571_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2571_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2571_right := by decide +kernel

private def box27686_29_gram2572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2571_left.bind (run row27686Orientation.signs 17 0x762161752173762132a0a273217332a0a27332a0a273a073a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram2572_run0 : Option (Grid 12) := box27686_29_gram2572_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2572_run0_eq : (box27686_29_gram2571_left.bind (run row27686Orientation.signs 17 0x762161752173762132a0a273217332a0a27332a0a273a073a072a371537143717031)) = box27686_29_gram2572_run0 := by decide +kernel

private theorem box27686_29_gram2572_run : box27686_29_gram2571_left.bind (run row27686Orientation.signs 17 0x762161752173762132a0a273217332a0a27332a0a273a073a072a371537143717031) = box27686_29_gram2572_run0 :=
  box27686_29_gram2572_run0_eq

private def box27686_29_gram2572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2572_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2572_left : Option (Grid 12) := box27686_29_gram2572_leftRows.map Grid.ofRows
private theorem box27686_29_gram2572_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2572_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2572_left := by decide +kernel

private def box27686_29_gram2572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2572_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2572_right : Option (Grid 12) := box27686_29_gram2572_rightRows.map Grid.ofRows
private theorem box27686_29_gram2572_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2572_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2572_right := by decide +kernel

private def box27686_29_gram2573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2572_left.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a38287329671826186217621984086b996b884a798b66175a27382738173217387a196717051973150318621762132a0a9409840a273827381732173a07380739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2573_run0 : Option (Grid 12) := box27686_29_gram2573_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2573_run0_eq : (box27686_29_gram2572_left.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a38287329671826186217621984086b996b884a798b66175a27382738173217387a196717051973150318621762132a0a9409840a273827381732173a07380739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371)) = box27686_29_gram2573_run0 := by decide +kernel

private def box27686_29_gram2573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2573_run0.bind (run row27686Orientation.signs 26 0x409884a798b687a390a380a3a07380a2a38287329671826186217621984086b996b884a798b66175a27382738173217387a19671))).map Grid.toRows)
private def box27686_29_gram2573_run32 : Option (Grid 12) := box27686_29_gram2573_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2573_run32_eq : (box27686_29_gram2573_run0.bind (run row27686Orientation.signs 26 0x409884a798b687a390a380a3a07380a2a38287329671826186217621984086b996b884a798b66175a27382738173217387a19671)) = box27686_29_gram2573_run32 := by decide +kernel

private theorem box27686_29_gram2573_run : box27686_29_gram2572_left.bind (run row27686Orientation.signs 58 0x409884a798b687a390a380a3a07380a2a38287329671826186217621984086b996b884a798b66175a27382738173217387a196717051973150318621762132a0a9409840a273827381732173a07380739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371) = box27686_29_gram2573_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x409884a798b687a390a380a3a07380a2a38287329671826186217621984086b996b884a798b66175a27382738173217387a196717051973150318621762132a0a9409840a273827381732173a07380739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371 box27686_29_gram2573_run0_eq (box27686_29_gram2573_run32_eq)

def box27686_29_gram2573 : Tree 12 := .close 58 0x409884a798b687a390a380a3a07380a2a38287329671826186217621984086b996b884a798b66175a27382738173217387a196717051973150318621762132a0a9409840a273827381732173a07380739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371
private theorem box27686_29_gram2573_checked : box27686_29_gram2573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2572_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2573_run (by decide +kernel)

private def box27686_29_gram2574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2572_right.bind (run row27686Orientation.signs 18 0x217332a0a940a273a051705150315371403132a043a76175a273a073507375a1a471a371))).map Grid.toRows)
private def box27686_29_gram2574_run0 : Option (Grid 12) := box27686_29_gram2574_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2574_run0_eq : (box27686_29_gram2572_right.bind (run row27686Orientation.signs 18 0x217332a0a940a273a051705150315371403132a043a76175a273a073507375a1a471a371)) = box27686_29_gram2574_run0 := by decide +kernel

private theorem box27686_29_gram2574_run : box27686_29_gram2572_right.bind (run row27686Orientation.signs 18 0x217332a0a940a273a051705150315371403132a043a76175a273a073507375a1a471a371) = box27686_29_gram2574_run0 :=
  box27686_29_gram2574_run0_eq

private def box27686_29_gram2574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2574_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2574_left : Option (Grid 12) := box27686_29_gram2574_leftRows.map Grid.ofRows
private theorem box27686_29_gram2574_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2574_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2574_left := by decide +kernel

private def box27686_29_gram2574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2574_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2574_right : Option (Grid 12) := box27686_29_gram2574_rightRows.map Grid.ofRows
private theorem box27686_29_gram2574_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2574_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2574_right := by decide +kernel

private def box27686_29_gram2575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2574_left.bind (run row27686Orientation.signs 17 0x96b898b6987387a19671867197317621984084a781a787a380a39143a471a3714371))).map Grid.toRows)
private def box27686_29_gram2575_run0 : Option (Grid 12) := box27686_29_gram2575_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2575_run0_eq : (box27686_29_gram2574_left.bind (run row27686Orientation.signs 17 0x96b898b6987387a19671867197317621984084a781a787a380a39143a471a3714371)) = box27686_29_gram2575_run0 := by decide +kernel

private theorem box27686_29_gram2575_run : box27686_29_gram2574_left.bind (run row27686Orientation.signs 17 0x96b898b6987387a19671867197317621984084a781a787a380a39143a471a3714371) = box27686_29_gram2575_run0 :=
  box27686_29_gram2575_run0_eq

def box27686_29_gram2575 : Tree 12 := .close 17 0x96b898b6987387a19671867197317621984084a781a787a380a39143a471a3714371
private theorem box27686_29_gram2575_checked : box27686_29_gram2575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2574_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2575_run (by decide +kernel)

private def box27686_29_gram2576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2574_right.bind (run row27686Orientation.signs 25 0x96b898b6967186719731762198a0a94081a7617587a390a380a32173a07380739143a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_29_gram2576_run0 : Option (Grid 12) := box27686_29_gram2576_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2576_run0_eq : (box27686_29_gram2574_right.bind (run row27686Orientation.signs 25 0x96b898b6967186719731762198a0a94081a7617587a390a380a32173a07380739143a07287a175a1a471a371437170317621)) = box27686_29_gram2576_run0 := by decide +kernel

private theorem box27686_29_gram2576_run : box27686_29_gram2574_right.bind (run row27686Orientation.signs 25 0x96b898b6967186719731762198a0a94081a7617587a390a380a32173a07380739143a07287a175a1a471a371437170317621) = box27686_29_gram2576_run0 :=
  box27686_29_gram2576_run0_eq

def box27686_29_gram2576 : Tree 12 := .close 25 0x96b898b6967186719731762198a0a94081a7617587a390a380a32173a07380739143a07287a175a1a471a371437170317621
private theorem box27686_29_gram2576_checked : box27686_29_gram2576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2574_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2576_run (by decide +kernel)

def box27686_29_gram2574 : Tree 12 := .split 18 0x217332a0a940a273a051705150315371403132a043a76175a273a073507375a1a471a371 1 7 (-45873244227345) box27686_29_gram2575 box27686_29_gram2576
private theorem box27686_29_gram2574_checked : box27686_29_gram2574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2572_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2574_run box27686_29_gram2574_left_eq box27686_29_gram2574_right_eq box27686_29_gram2575_checked box27686_29_gram2576_checked

def box27686_29_gram2572 : Tree 12 := .split 17 0x762161752173762132a0a273217332a0a27332a0a273a073a072a371537143717031 1 10 (136203488554297) box27686_29_gram2573 box27686_29_gram2574
private theorem box27686_29_gram2572_checked : box27686_29_gram2572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2571_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2572_run box27686_29_gram2572_left_eq box27686_29_gram2572_right_eq box27686_29_gram2573_checked box27686_29_gram2574_checked

private def box27686_29_gram2577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2571_right.bind (run row27686Orientation.signs 32 0x762132a06175a2732173762132a06175a273762132a06175a273762132a0a2732173a07395717051954197315031403132a087a3a273a07350739143a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram2577_run0 : Option (Grid 12) := box27686_29_gram2577_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2577_run0_eq : (box27686_29_gram2571_right.bind (run row27686Orientation.signs 32 0x762132a06175a2732173762132a06175a273762132a06175a273762132a0a2732173a07395717051954197315031403132a087a3a273a07350739143a072a371537143717031)) = box27686_29_gram2577_run0 := by decide +kernel

private def box27686_29_gram2577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2577_run0.bind (run row27686Orientation.signs 3 0x762132a06175))).map Grid.toRows)
private def box27686_29_gram2577_run32 : Option (Grid 12) := box27686_29_gram2577_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2577_run32_eq : (box27686_29_gram2577_run0.bind (run row27686Orientation.signs 3 0x762132a06175)) = box27686_29_gram2577_run32 := by decide +kernel

private theorem box27686_29_gram2577_run : box27686_29_gram2571_right.bind (run row27686Orientation.signs 35 0x762132a06175a2732173762132a06175a273762132a06175a273762132a0a2732173a07395717051954197315031403132a087a3a273a07350739143a072a371537143717031) = box27686_29_gram2577_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x762132a06175a2732173762132a06175a273762132a06175a273762132a0a2732173a07395717051954197315031403132a087a3a273a07350739143a072a371537143717031 box27686_29_gram2577_run0_eq (box27686_29_gram2577_run32_eq)

private def box27686_29_gram2577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2577_run32 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2577_left : Option (Grid 12) := box27686_29_gram2577_leftRows.map Grid.ofRows
private theorem box27686_29_gram2577_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2577_run32 0 0 1 10 (136203488554297) false = box27686_29_gram2577_left := by decide +kernel

private def box27686_29_gram2577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2577_run32 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2577_right : Option (Grid 12) := box27686_29_gram2577_rightRows.map Grid.ofRows
private theorem box27686_29_gram2577_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2577_run32 0 0 1 10 (136203488554297) true = box27686_29_gram2577_right := by decide +kernel

private def box27686_29_gram2578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2577_left.bind (run row27686Orientation.signs 32 0x1083817380a281628732826186b996b898b69671973186217621984086b998b682738173217380739753954391439671867153717051403132a0984084a743a7617587a380a3a273a073807350739753954387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2578_run0 : Option (Grid 12) := box27686_29_gram2578_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2578_run0_eq : (box27686_29_gram2577_left.bind (run row27686Orientation.signs 32 0x1083817380a281628732826186b996b898b69671973186217621984086b998b682738173217380739753954391439671867153717051403132a0984084a743a7617587a380a3a273a073807350739753954387a175a154a182a1a471a371)) = box27686_29_gram2578_run0 := by decide +kernel

private def box27686_29_gram2578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2578_run0.bind (run row27686Orientation.signs 15 0x1083817380a281628732826186b996b898b69671973186217621984086b9))).map Grid.toRows)
private def box27686_29_gram2578_run32 : Option (Grid 12) := box27686_29_gram2578_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2578_run32_eq : (box27686_29_gram2578_run0.bind (run row27686Orientation.signs 15 0x1083817380a281628732826186b996b898b69671973186217621984086b9)) = box27686_29_gram2578_run32 := by decide +kernel

private theorem box27686_29_gram2578_run : box27686_29_gram2577_left.bind (run row27686Orientation.signs 47 0x1083817380a281628732826186b996b898b69671973186217621984086b998b682738173217380739753954391439671867153717051403132a0984084a743a7617587a380a3a273a073807350739753954387a175a154a182a1a471a371) = box27686_29_gram2578_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x1083817380a281628732826186b996b898b69671973186217621984086b998b682738173217380739753954391439671867153717051403132a0984084a743a7617587a380a3a273a073807350739753954387a175a154a182a1a471a371 box27686_29_gram2578_run0_eq (box27686_29_gram2578_run32_eq)

def box27686_29_gram2578 : Tree 12 := .close 47 0x1083817380a281628732826186b996b898b69671973186217621984086b998b682738173217380739753954391439671867153717051403132a0984084a743a7617587a380a3a273a073807350739753954387a175a154a182a1a471a371
private theorem box27686_29_gram2578_checked : box27686_29_gram2578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2577_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2578_run (by decide +kernel)

private def box27686_29_gram2579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2577_right.bind (run row27686Orientation.signs 32 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a27382738173217387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a0a94021a76175a273827381732173807387a182a1a051705197315031762132a021a76175a27381732173a07397539543914387a153717051403132a043a787a3a2738173a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2579_run0 : Option (Grid 12) := box27686_29_gram2579_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2579_run0_eq : (box27686_29_gram2577_right.bind (run row27686Orientation.signs 32 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a27382738173217387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a0a94021a76175a273827381732173807387a182a1a051705197315031762132a021a76175a27381732173a07397539543914387a153717051403132a043a787a3a2738173a073507387a175a154a1a471a371)) = box27686_29_gram2579_run0 := by decide +kernel

private def box27686_29_gram2579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2579_run0.bind (run row27686Orientation.signs 32 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a27382738173217387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a0a94021a76175a273827381732173807387a1))).map Grid.toRows)
private def box27686_29_gram2579_run32 : Option (Grid 12) := box27686_29_gram2579_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2579_run32_eq : (box27686_29_gram2579_run0.bind (run row27686Orientation.signs 32 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a27382738173217387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a0a94021a76175a273827381732173807387a1)) = box27686_29_gram2579_run32 := by decide +kernel

private def box27686_29_gram2579_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2579_run32.bind (run row27686Orientation.signs 32 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a27382738173217387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a2738273817321738073))).map Grid.toRows)
private def box27686_29_gram2579_run64 : Option (Grid 12) := box27686_29_gram2579_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2579_run64_eq : (box27686_29_gram2579_run32.bind (run row27686Orientation.signs 32 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a27382738173217387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a2738273817321738073)) = box27686_29_gram2579_run64 := by decide +kernel

private def box27686_29_gram2579_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2579_run64.bind (run row27686Orientation.signs 32 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a273827381732173))).map Grid.toRows)
private def box27686_29_gram2579_run96 : Option (Grid 12) := box27686_29_gram2579_run96Rows.map Grid.ofRows
private theorem box27686_29_gram2579_run96_eq : (box27686_29_gram2579_run64.bind (run row27686Orientation.signs 32 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a273827381732173)) = box27686_29_gram2579_run96 := by decide +kernel

private def box27686_29_gram2579_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2579_run96.bind (run row27686Orientation.signs 8 0x86b996b898b686b996b898b686b998b6))).map Grid.toRows)
private def box27686_29_gram2579_run128 : Option (Grid 12) := box27686_29_gram2579_run128Rows.map Grid.ofRows
private theorem box27686_29_gram2579_run128_eq : (box27686_29_gram2579_run96.bind (run row27686Orientation.signs 8 0x86b996b898b686b996b898b686b998b6)) = box27686_29_gram2579_run128 := by decide +kernel

private theorem box27686_29_gram2579_run : box27686_29_gram2577_right.bind (run row27686Orientation.signs 136 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a27382738173217387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a0a94021a76175a273827381732173807387a182a1a051705197315031762132a021a76175a27381732173a07397539543914387a153717051403132a043a787a3a2738173a073507387a175a154a1a471a371) = box27686_29_gram2579_run128 :=
  run_from_eq row27686Orientation.signs 32 104 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a27382738173217387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a0a94021a76175a273827381732173807387a182a1a051705197315031762132a021a76175a27381732173a07397539543914387a153717051403132a043a787a3a2738173a073507387a175a154a1a471a371 box27686_29_gram2579_run0_eq (run_from_eq row27686Orientation.signs 32 72 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a27382738173217387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a0a94021a76175a273827381732173807387a1 box27686_29_gram2579_run32_eq (run_from_eq row27686Orientation.signs 32 40 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a27382738173217387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a2738273817321738073 box27686_29_gram2579_run64_eq (run_from_eq row27686Orientation.signs 32 8 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a273827381732173 box27686_29_gram2579_run96_eq (box27686_29_gram2579_run128_eq))))

private def box27686_29_gram2579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2579_run128 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2579_left : Option (Grid 12) := box27686_29_gram2579_leftRows.map Grid.ofRows
private theorem box27686_29_gram2579_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2579_run128 0 0 1 7 (-45873244227345) false = box27686_29_gram2579_left := by decide +kernel

private def box27686_29_gram2579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2579_run128 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2579_right : Option (Grid 12) := box27686_29_gram2579_rightRows.map Grid.ofRows
private theorem box27686_29_gram2579_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2579_run128 0 0 1 7 (-45873244227345) true = box27686_29_gram2579_right := by decide +kernel

private def box27686_29_gram2580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2579_left.bind (run row27686Orientation.signs 32 0x2186617582a3a2738173a382873282618621762132a086b996b898b69675617587a382a3a27381732173a073985397539543a07275a15471a371537143717051973170317621))).map Grid.toRows)
private def box27686_29_gram2580_run0 : Option (Grid 12) := box27686_29_gram2580_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2580_run0_eq : (box27686_29_gram2579_left.bind (run row27686Orientation.signs 32 0x2186617582a3a2738173a382873282618621762132a086b996b898b69675617587a382a3a27381732173a073985397539543a07275a15471a371537143717051973170317621)) = box27686_29_gram2580_run0 := by decide +kernel

private def box27686_29_gram2580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2580_run0.bind (run row27686Orientation.signs 3 0x2186617582a3))).map Grid.toRows)
private def box27686_29_gram2580_run32 : Option (Grid 12) := box27686_29_gram2580_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2580_run32_eq : (box27686_29_gram2580_run0.bind (run row27686Orientation.signs 3 0x2186617582a3)) = box27686_29_gram2580_run32 := by decide +kernel

private theorem box27686_29_gram2580_run : box27686_29_gram2579_left.bind (run row27686Orientation.signs 35 0x2186617582a3a2738173a382873282618621762132a086b996b898b69675617587a382a3a27381732173a073985397539543a07275a15471a371537143717051973170317621) = box27686_29_gram2580_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x2186617582a3a2738173a382873282618621762132a086b996b898b69675617587a382a3a27381732173a073985397539543a07275a15471a371537143717051973170317621 box27686_29_gram2580_run0_eq (box27686_29_gram2580_run32_eq)

def box27686_29_gram2580 : Tree 12 := .close 35 0x2186617582a3a2738173a382873282618621762132a086b996b898b69675617587a382a3a27381732173a073985397539543a07275a15471a371537143717051973170317621
private theorem box27686_29_gram2580_checked : box27686_29_gram2580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2579_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2580_run (by decide +kernel)

private def box27686_29_gram2581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2579_right.bind (run row27686Orientation.signs 32 0x98b6967197318621762198a0a94086b996b882a721a798b69675617582a380a3a2738173a07380739753954391439043a07287a175a154a1a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_29_gram2581_run0 : Option (Grid 12) := box27686_29_gram2581_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2581_run0_eq : (box27686_29_gram2579_right.bind (run row27686Orientation.signs 32 0x98b6967197318621762198a0a94086b996b882a721a798b69675617582a380a3a2738173a07380739753954391439043a07287a175a154a1a4715471a37153714371973170317621)) = box27686_29_gram2581_run0 := by decide +kernel

private def box27686_29_gram2581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2581_run0.bind (run row27686Orientation.signs 4 0x98b6967197318621))).map Grid.toRows)
private def box27686_29_gram2581_run32 : Option (Grid 12) := box27686_29_gram2581_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2581_run32_eq : (box27686_29_gram2581_run0.bind (run row27686Orientation.signs 4 0x98b6967197318621)) = box27686_29_gram2581_run32 := by decide +kernel

private theorem box27686_29_gram2581_run : box27686_29_gram2579_right.bind (run row27686Orientation.signs 36 0x98b6967197318621762198a0a94086b996b882a721a798b69675617582a380a3a2738173a07380739753954391439043a07287a175a154a1a4715471a37153714371973170317621) = box27686_29_gram2581_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b6967197318621762198a0a94086b996b882a721a798b69675617582a380a3a2738173a07380739753954391439043a07287a175a154a1a4715471a37153714371973170317621 box27686_29_gram2581_run0_eq (box27686_29_gram2581_run32_eq)

def box27686_29_gram2581 : Tree 12 := .close 36 0x98b6967197318621762198a0a94086b996b882a721a798b69675617582a380a3a2738173a07380739753954391439043a07287a175a154a1a4715471a37153714371973170317621
private theorem box27686_29_gram2581_checked : box27686_29_gram2581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2579_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2581_run (by decide +kernel)

def box27686_29_gram2579 : Tree 12 := .split 136 0x86b996b898b686b996b898b686b998b69671862186b998b661758273217382a196718621762132a086b921a798b66175a2738273217396718621762132a086b921a798b661758573a27382738173217387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a086b921a798b66175a273827381732173807387a182a196718621762198a032a0a94021a76175a273827381732173807387a182a1a051705197315031762132a021a76175a27381732173a07397539543914387a153717051403132a043a787a3a2738173a073507387a175a154a1a471a371 1 7 (-45873244227345) box27686_29_gram2580 box27686_29_gram2581
private theorem box27686_29_gram2579_checked : box27686_29_gram2579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2577_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2579_run box27686_29_gram2579_left_eq box27686_29_gram2579_right_eq box27686_29_gram2580_checked box27686_29_gram2581_checked

def box27686_29_gram2577 : Tree 12 := .split 35 0x762132a06175a2732173762132a06175a273762132a06175a273762132a0a2732173a07395717051954197315031403132a087a3a273a07350739143a072a371537143717031 1 10 (136203488554297) box27686_29_gram2578 box27686_29_gram2579
private theorem box27686_29_gram2577_checked : box27686_29_gram2577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2571_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2577_run box27686_29_gram2577_left_eq box27686_29_gram2577_right_eq box27686_29_gram2578_checked box27686_29_gram2579_checked

def box27686_29_gram2571 : Tree 12 := .split 10 0x61a5a65376536352527363725371327075a17031 3 7 (62495161038212) box27686_29_gram2572 box27686_29_gram2577
private theorem box27686_29_gram2571_checked : box27686_29_gram2571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2570_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2571_run box27686_29_gram2571_left_eq box27686_29_gram2571_right_eq box27686_29_gram2572_checked box27686_29_gram2577_checked

private def box27686_29_gram2582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2570_right.bind (run row27686Orientation.signs 16 0x61a5a653765363526320321052732173607275a15471a3715371437170312130))).map Grid.toRows)
private def box27686_29_gram2582_run0 : Option (Grid 12) := box27686_29_gram2582_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2582_run0_eq : (box27686_29_gram2570_right.bind (run row27686Orientation.signs 16 0x61a5a653765363526320321052732173607275a15471a3715371437170312130)) = box27686_29_gram2582_run0 := by decide +kernel

private theorem box27686_29_gram2582_run : box27686_29_gram2570_right.bind (run row27686Orientation.signs 16 0x61a5a653765363526320321052732173607275a15471a3715371437170312130) = box27686_29_gram2582_run0 :=
  box27686_29_gram2582_run0_eq

private def box27686_29_gram2582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2582_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2582_left : Option (Grid 12) := box27686_29_gram2582_leftRows.map Grid.ofRows
private theorem box27686_29_gram2582_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2582_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2582_left := by decide +kernel

private def box27686_29_gram2582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2582_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2582_right : Option (Grid 12) := box27686_29_gram2582_rightRows.map Grid.ofRows
private theorem box27686_29_gram2582_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2582_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2582_right := by decide +kernel

private def box27686_29_gram2583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2582_left.bind (run row27686Orientation.signs 6 0x4031321043a72173a0727031))).map Grid.toRows)
private def box27686_29_gram2583_run0 : Option (Grid 12) := box27686_29_gram2583_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2583_run0_eq : (box27686_29_gram2582_left.bind (run row27686Orientation.signs 6 0x4031321043a72173a0727031)) = box27686_29_gram2583_run0 := by decide +kernel

private theorem box27686_29_gram2583_run : box27686_29_gram2582_left.bind (run row27686Orientation.signs 6 0x4031321043a72173a0727031) = box27686_29_gram2583_run0 :=
  box27686_29_gram2583_run0_eq

private def box27686_29_gram2583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2583_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2583_left : Option (Grid 12) := box27686_29_gram2583_leftRows.map Grid.ofRows
private theorem box27686_29_gram2583_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2583_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2583_left := by decide +kernel

private def box27686_29_gram2583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2583_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2583_right : Option (Grid 12) := box27686_29_gram2583_rightRows.map Grid.ofRows
private theorem box27686_29_gram2583_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2583_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2583_right := by decide +kernel

private def box27686_29_gram2584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2583_left.bind (run row27686Orientation.signs 20 0xb38484a76175217387a1762132a0a273827381732173954132a087a3a273a07387a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2584_run0 : Option (Grid 12) := box27686_29_gram2584_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2584_run0_eq : (box27686_29_gram2583_left.bind (run row27686Orientation.signs 20 0xb38484a76175217387a1762132a0a273827381732173954132a087a3a273a07387a154a1a471a371)) = box27686_29_gram2584_run0 := by decide +kernel

private theorem box27686_29_gram2584_run : box27686_29_gram2583_left.bind (run row27686Orientation.signs 20 0xb38484a76175217387a1762132a0a273827381732173954132a087a3a273a07387a154a1a471a371) = box27686_29_gram2584_run0 :=
  box27686_29_gram2584_run0_eq

private def box27686_29_gram2584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2584_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram2584_left : Option (Grid 12) := box27686_29_gram2584_leftRows.map Grid.ofRows
private theorem box27686_29_gram2584_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2584_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram2584_left := by decide +kernel

private def box27686_29_gram2584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2584_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram2584_right : Option (Grid 12) := box27686_29_gram2584_rightRows.map Grid.ofRows
private theorem box27686_29_gram2584_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2584_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram2584_right := by decide +kernel

private def box27686_29_gram2585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2584_left.bind (run row27686Orientation.signs 24 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904375a1a371437170317621))).map Grid.toRows)
private def box27686_29_gram2585_run0 : Option (Grid 12) := box27686_29_gram2585_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2585_run0_eq : (box27686_29_gram2584_left.bind (run row27686Orientation.signs 24 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904375a1a371437170317621)) = box27686_29_gram2585_run0 := by decide +kernel

private theorem box27686_29_gram2585_run : box27686_29_gram2584_left.bind (run row27686Orientation.signs 24 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904375a1a371437170317621) = box27686_29_gram2585_run0 :=
  box27686_29_gram2585_run0_eq

def box27686_29_gram2585 : Tree 12 := .close 24 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904375a1a371437170317621
private theorem box27686_29_gram2585_checked : box27686_29_gram2585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2584_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2585_run (by decide +kernel)

private def box27686_29_gram2586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2584_right.bind (run row27686Orientation.signs 32 0xb265b593b28382735273b571b37153719541534132a0b1766175b794b384b18482a3b193975395439143a07287a175a184a1b781a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_29_gram2586_run0 : Option (Grid 12) := box27686_29_gram2586_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2586_run0_eq : (box27686_29_gram2584_right.bind (run row27686Orientation.signs 32 0xb265b593b28382735273b571b37153719541534132a0b1766175b794b384b18482a3b193975395439143a07287a175a184a1b781a4715471a3715371437170317621)) = box27686_29_gram2586_run0 := by decide +kernel

private def box27686_29_gram2586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2586_run0.bind (run row27686Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27686_29_gram2586_run32 : Option (Grid 12) := box27686_29_gram2586_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2586_run32_eq : (box27686_29_gram2586_run0.bind (run row27686Orientation.signs 1 0xb265)) = box27686_29_gram2586_run32 := by decide +kernel

private theorem box27686_29_gram2586_run : box27686_29_gram2584_right.bind (run row27686Orientation.signs 33 0xb265b593b28382735273b571b37153719541534132a0b1766175b794b384b18482a3b193975395439143a07287a175a184a1b781a4715471a3715371437170317621) = box27686_29_gram2586_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb265b593b28382735273b571b37153719541534132a0b1766175b794b384b18482a3b193975395439143a07287a175a184a1b781a4715471a3715371437170317621 box27686_29_gram2586_run0_eq (box27686_29_gram2586_run32_eq)

def box27686_29_gram2586 : Tree 12 := .close 33 0xb265b593b28382735273b571b37153719541534132a0b1766175b794b384b18482a3b193975395439143a07287a175a184a1b781a4715471a3715371437170317621
private theorem box27686_29_gram2586_checked : box27686_29_gram2586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2584_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2586_run (by decide +kernel)

def box27686_29_gram2584 : Tree 12 := .split 20 0xb38484a76175217387a1762132a0a273827381732173954132a087a3a273a07387a154a1a471a371 1 7 (-34842497851675) box27686_29_gram2585 box27686_29_gram2586
private theorem box27686_29_gram2584_checked : box27686_29_gram2584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2583_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2584_run box27686_29_gram2584_left_eq box27686_29_gram2584_right_eq box27686_29_gram2585_checked box27686_29_gram2586_checked

private def box27686_29_gram2587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2583_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b6617582a398a2a37296718621762192a032a0a940617582a390a3a273827381732173a372762132a0a940617587a390a3a27321739753a37287a182a1a051954197315031762132a0a273217350739143a3725341403132a0a94043a7a273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2587_run0 : Option (Grid 12) := box27686_29_gram2587_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2587_run0_eq : (box27686_29_gram2583_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b6617582a398a2a37296718621762192a032a0a940617582a390a3a273827381732173a372762132a0a940617587a390a3a27321739753a37287a182a1a051954197315031762132a0a273217350739143a3725341403132a0a94043a7a273a07375a154a1a471a371)) = box27686_29_gram2587_run0 := by decide +kernel

private def box27686_29_gram2587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2587_run0.bind (run row27686Orientation.signs 27 0x81628132826186b996b821a798b6617582a398a2a37296718621762192a032a0a940617582a390a3a273827381732173a372762132a0))).map Grid.toRows)
private def box27686_29_gram2587_run32 : Option (Grid 12) := box27686_29_gram2587_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2587_run32_eq : (box27686_29_gram2587_run0.bind (run row27686Orientation.signs 27 0x81628132826186b996b821a798b6617582a398a2a37296718621762192a032a0a940617582a390a3a273827381732173a372762132a0)) = box27686_29_gram2587_run32 := by decide +kernel

private theorem box27686_29_gram2587_run : box27686_29_gram2583_right.bind (run row27686Orientation.signs 59 0x81628132826186b996b821a798b6617582a398a2a37296718621762192a032a0a940617582a390a3a273827381732173a372762132a0a940617587a390a3a27321739753a37287a182a1a051954197315031762132a0a273217350739143a3725341403132a0a94043a7a273a07375a154a1a471a371) = box27686_29_gram2587_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x81628132826186b996b821a798b6617582a398a2a37296718621762192a032a0a940617582a390a3a273827381732173a372762132a0a940617587a390a3a27321739753a37287a182a1a051954197315031762132a0a273217350739143a3725341403132a0a94043a7a273a07375a154a1a471a371 box27686_29_gram2587_run0_eq (box27686_29_gram2587_run32_eq)

def box27686_29_gram2587 : Tree 12 := .close 59 0x81628132826186b996b821a798b6617582a398a2a37296718621762192a032a0a940617582a390a3a273827381732173a372762132a0a940617587a390a3a27321739753a37287a182a1a051954197315031762132a0a273217350739143a3725341403132a0a94043a7a273a07375a154a1a471a371
private theorem box27686_29_gram2587_checked : box27686_29_gram2587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2583_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2587_run (by decide +kernel)

def box27686_29_gram2583 : Tree 12 := .split 6 0x4031321043a72173a0727031 1 10 (136203488554297) box27686_29_gram2584 box27686_29_gram2587
private theorem box27686_29_gram2583_checked : box27686_29_gram2583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2582_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2583_run box27686_29_gram2583_left_eq box27686_29_gram2583_right_eq box27686_29_gram2584_checked box27686_29_gram2587_checked

private def box27686_29_gram2588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2582_right.bind (run row27686Orientation.signs 32 0x7621817321738073a37287a132a0617587a3a2738273a073a372762132a087a3a2732173a073a372973132a0a2739143403132a043a7a273a073a072a37143717031))).map Grid.toRows)
private def box27686_29_gram2588_run0 : Option (Grid 12) := box27686_29_gram2588_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2588_run0_eq : (box27686_29_gram2582_right.bind (run row27686Orientation.signs 32 0x7621817321738073a37287a132a0617587a3a2738273a073a372762132a087a3a2732173a073a372973132a0a2739143403132a043a7a273a073a072a37143717031)) = box27686_29_gram2588_run0 := by decide +kernel

private def box27686_29_gram2588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2588_run0.bind (run row27686Orientation.signs 1 0x7621))).map Grid.toRows)
private def box27686_29_gram2588_run32 : Option (Grid 12) := box27686_29_gram2588_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2588_run32_eq : (box27686_29_gram2588_run0.bind (run row27686Orientation.signs 1 0x7621)) = box27686_29_gram2588_run32 := by decide +kernel

private theorem box27686_29_gram2588_run : box27686_29_gram2582_right.bind (run row27686Orientation.signs 33 0x7621817321738073a37287a132a0617587a3a2738273a073a372762132a087a3a2732173a073a372973132a0a2739143403132a043a7a273a073a072a37143717031) = box27686_29_gram2588_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x7621817321738073a37287a132a0617587a3a2738273a073a372762132a087a3a2732173a073a372973132a0a2739143403132a043a7a273a073a072a37143717031 box27686_29_gram2588_run0_eq (box27686_29_gram2588_run32_eq)

private def box27686_29_gram2588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2588_run32 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2588_left : Option (Grid 12) := box27686_29_gram2588_leftRows.map Grid.ofRows
private theorem box27686_29_gram2588_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2588_run32 0 0 1 10 (136203488554297) false = box27686_29_gram2588_left := by decide +kernel

private def box27686_29_gram2588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2588_run32 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2588_right : Option (Grid 12) := box27686_29_gram2588_rightRows.map Grid.ofRows
private theorem box27686_29_gram2588_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2588_run32 0 0 1 10 (136203488554297) true = box27686_29_gram2588_right := by decide +kernel

private def box27686_29_gram2589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2588_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663718621984086b996b884a782a798b69675617587a186217621984096b884a721a798b69675617582a3a273817321738073975387a182a15371954153418621762132a0984084a721a7617587a382a3a2738173a07387a175a154a182a1a371))).map Grid.toRows)
private def box27686_29_gram2589_run0 : Option (Grid 12) := box27686_29_gram2589_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2589_run0_eq : (box27686_29_gram2588_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663718621984086b996b884a782a798b69675617587a186217621984096b884a721a798b69675617582a3a273817321738073975387a182a15371954153418621762132a0984084a721a7617587a382a3a2738173a07387a175a154a182a1a371)) = box27686_29_gram2589_run0 := by decide +kernel

private def box27686_29_gram2589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2589_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b663718621984086b996b884a782a798b69675617587a186217621984096b884a7))).map Grid.toRows)
private def box27686_29_gram2589_run32 : Option (Grid 12) := box27686_29_gram2589_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2589_run32_eq : (box27686_29_gram2589_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b663718621984086b996b884a782a798b69675617587a186217621984096b884a7)) = box27686_29_gram2589_run32 := by decide +kernel

private theorem box27686_29_gram2589_run : box27686_29_gram2588_left.bind (run row27686Orientation.signs 52 0x63b996b8b39898b663718621984086b996b884a782a798b69675617587a186217621984096b884a721a798b69675617582a3a273817321738073975387a182a15371954153418621762132a0984084a721a7617587a382a3a2738173a07387a175a154a182a1a371) = box27686_29_gram2589_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b996b8b39898b663718621984086b996b884a782a798b69675617587a186217621984096b884a721a798b69675617582a3a273817321738073975387a182a15371954153418621762132a0984084a721a7617587a382a3a2738173a07387a175a154a182a1a371 box27686_29_gram2589_run0_eq (box27686_29_gram2589_run32_eq)

def box27686_29_gram2589 : Tree 12 := .close 52 0x63b996b8b39898b663718621984086b996b884a782a798b69675617587a186217621984096b884a721a798b69675617582a3a273817321738073975387a182a15371954153418621762132a0984084a721a7617587a382a3a2738173a07387a175a154a182a1a371
private theorem box27686_29_gram2589_checked : box27686_29_gram2589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2588_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2589_run (by decide +kernel)

private def box27686_29_gram2590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2588_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b69675617582a3a2738173217397539543a3725371954153418621762132a0984084a743a782a732a721a7617587a382a3a2738173a07387a175a154a180a1a371))).map Grid.toRows)
private def box27686_29_gram2590_run0 : Option (Grid 12) := box27686_29_gram2590_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2590_run0_eq : (box27686_29_gram2588_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b69675617582a3a2738173217397539543a3725371954153418621762132a0984084a743a782a732a721a7617587a382a3a2738173a07387a175a154a180a1a371)) = box27686_29_gram2590_run0 := by decide +kernel

private def box27686_29_gram2590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2590_run0.bind (run row27686Orientation.signs 7 0x81628132826186b996b821a798b6))).map Grid.toRows)
private def box27686_29_gram2590_run32 : Option (Grid 12) := box27686_29_gram2590_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2590_run32_eq : (box27686_29_gram2590_run0.bind (run row27686Orientation.signs 7 0x81628132826186b996b821a798b6)) = box27686_29_gram2590_run32 := by decide +kernel

private theorem box27686_29_gram2590_run : box27686_29_gram2588_right.bind (run row27686Orientation.signs 39 0x81628132826186b996b821a798b69675617582a3a2738173217397539543a3725371954153418621762132a0984084a743a782a732a721a7617587a382a3a2738173a07387a175a154a180a1a371) = box27686_29_gram2590_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x81628132826186b996b821a798b69675617582a3a2738173217397539543a3725371954153418621762132a0984084a743a782a732a721a7617587a382a3a2738173a07387a175a154a180a1a371 box27686_29_gram2590_run0_eq (box27686_29_gram2590_run32_eq)

def box27686_29_gram2590 : Tree 12 := .close 39 0x81628132826186b996b821a798b69675617582a3a2738173217397539543a3725371954153418621762132a0984084a743a782a732a721a7617587a382a3a2738173a07387a175a154a180a1a371
private theorem box27686_29_gram2590_checked : box27686_29_gram2590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2588_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2590_run (by decide +kernel)

def box27686_29_gram2588 : Tree 12 := .split 33 0x7621817321738073a37287a132a0617587a3a2738273a073a372762132a087a3a2732173a073a372973132a0a2739143403132a043a7a273a073a072a37143717031 1 10 (136203488554297) box27686_29_gram2589 box27686_29_gram2590
private theorem box27686_29_gram2588_checked : box27686_29_gram2588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2582_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2588_run box27686_29_gram2588_left_eq box27686_29_gram2588_right_eq box27686_29_gram2589_checked box27686_29_gram2590_checked

def box27686_29_gram2582 : Tree 12 := .split 16 0x61a5a653765363526320321052732173607275a15471a3715371437170312130 3 7 (62495161038212) box27686_29_gram2583 box27686_29_gram2588
private theorem box27686_29_gram2582_checked : box27686_29_gram2582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2570_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2582_run box27686_29_gram2582_left_eq box27686_29_gram2582_right_eq box27686_29_gram2583_checked box27686_29_gram2588_checked

def box27686_29_gram2570 : Tree 12 := .split 4 0x43a775a1a471a371 1 7 (-40357871039510) box27686_29_gram2571 box27686_29_gram2582
theorem box27686_29_gram2570_checked : box27686_29_gram2570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2558_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2570_run box27686_29_gram2570_left_eq box27686_29_gram2570_right_eq box27686_29_gram2571_checked box27686_29_gram2582_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
