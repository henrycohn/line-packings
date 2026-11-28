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
private def box27686_28_gram2398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2386_right.bind (run row27686Orientation.signs 10 0x321043a721737653637275a154a1a471a3712130))).map Grid.toRows)
private def box27686_28_gram2398_run0 : Option (Grid 12) := box27686_28_gram2398_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2398_run0_eq : (box27686_28_gram2386_right.bind (run row27686Orientation.signs 10 0x321043a721737653637275a154a1a471a3712130)) = box27686_28_gram2398_run0 := by decide +kernel

private theorem box27686_28_gram2398_run : box27686_28_gram2386_right.bind (run row27686Orientation.signs 10 0x321043a721737653637275a154a1a471a3712130) = box27686_28_gram2398_run0 :=
  box27686_28_gram2398_run0_eq

private def box27686_28_gram2398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2398_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2398_left : Option (Grid 12) := box27686_28_gram2398_leftRows.map Grid.ofRows
private theorem box27686_28_gram2398_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2398_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2398_left := by decide +kernel

private def box27686_28_gram2398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2398_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2398_right : Option (Grid 12) := box27686_28_gram2398_rightRows.map Grid.ofRows
private theorem box27686_28_gram2398_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2398_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2398_right := by decide +kernel

private def box27686_28_gram2399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2398_left.bind (run row27686Orientation.signs 15 0x61a5a65376536352527332a0a273a073537132706372a07275a1a3717031))).map Grid.toRows)
private def box27686_28_gram2399_run0 : Option (Grid 12) := box27686_28_gram2399_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2399_run0_eq : (box27686_28_gram2398_left.bind (run row27686Orientation.signs 15 0x61a5a65376536352527332a0a273a073537132706372a07275a1a3717031)) = box27686_28_gram2399_run0 := by decide +kernel

private theorem box27686_28_gram2399_run : box27686_28_gram2398_left.bind (run row27686Orientation.signs 15 0x61a5a65376536352527332a0a273a073537132706372a07275a1a3717031) = box27686_28_gram2399_run0 :=
  box27686_28_gram2399_run0_eq

private def box27686_28_gram2399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2399_run0 0 0 3 7 (62122013767611) false).map Grid.toRows)
private def box27686_28_gram2399_left : Option (Grid 12) := box27686_28_gram2399_leftRows.map Grid.ofRows
private theorem box27686_28_gram2399_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2399_run0 0 0 3 7 (62122013767611) false = box27686_28_gram2399_left := by decide +kernel

private def box27686_28_gram2399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2399_run0 0 0 3 7 (62122013767611) true).map Grid.toRows)
private def box27686_28_gram2399_right : Option (Grid 12) := box27686_28_gram2399_rightRows.map Grid.ofRows
private theorem box27686_28_gram2399_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2399_run0 0 0 3 7 (62122013767611) true = box27686_28_gram2399_right := by decide +kernel

private def box27686_28_gram2400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2399_left.bind (run row27686Orientation.signs 18 0x762161752173762132a06175a2732173762132a09574a2732173a072a371537143717031))).map Grid.toRows)
private def box27686_28_gram2400_run0 : Option (Grid 12) := box27686_28_gram2400_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2400_run0_eq : (box27686_28_gram2399_left.bind (run row27686Orientation.signs 18 0x762161752173762132a06175a2732173762132a09574a2732173a072a371537143717031)) = box27686_28_gram2400_run0 := by decide +kernel

private theorem box27686_28_gram2400_run : box27686_28_gram2399_left.bind (run row27686Orientation.signs 18 0x762161752173762132a06175a2732173762132a09574a2732173a072a371537143717031) = box27686_28_gram2400_run0 :=
  box27686_28_gram2400_run0_eq

private def box27686_28_gram2400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2400_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2400_left : Option (Grid 12) := box27686_28_gram2400_leftRows.map Grid.ofRows
private theorem box27686_28_gram2400_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2400_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2400_left := by decide +kernel

private def box27686_28_gram2400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2400_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2400_right : Option (Grid 12) := box27686_28_gram2400_rightRows.map Grid.ofRows
private theorem box27686_28_gram2400_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2400_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2400_right := by decide +kernel

private def box27686_28_gram2401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2400_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661758273967197318621762132a09840a273827381732173a0738073914390437051403132a084a743a7617587a3a273a073507387a175a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2401_run0 : Option (Grid 12) := box27686_28_gram2401_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2401_run0_eq : (box27686_28_gram2400_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661758273967197318621762132a09840a273827381732173a0738073914390437051403132a084a743a7617587a3a273a073507387a175a182a1a471a371)) = box27686_28_gram2401_run0 := by decide +kernel

private def box27686_28_gram2401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2401_run0.bind (run row27686Orientation.signs 5 0x81628132826186b996b8))).map Grid.toRows)
private def box27686_28_gram2401_run32 : Option (Grid 12) := box27686_28_gram2401_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2401_run32_eq : (box27686_28_gram2401_run0.bind (run row27686Orientation.signs 5 0x81628132826186b996b8)) = box27686_28_gram2401_run32 := by decide +kernel

private theorem box27686_28_gram2401_run : box27686_28_gram2400_left.bind (run row27686Orientation.signs 37 0x81628132826186b996b898b661758273967197318621762132a09840a273827381732173a0738073914390437051403132a084a743a7617587a3a273a073507387a175a182a1a471a371) = box27686_28_gram2401_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x81628132826186b996b898b661758273967197318621762132a09840a273827381732173a0738073914390437051403132a084a743a7617587a3a273a073507387a175a182a1a471a371 box27686_28_gram2401_run0_eq (box27686_28_gram2401_run32_eq)

def box27686_28_gram2401 : Tree 12 := .close 37 0x81628132826186b996b898b661758273967197318621762132a09840a273827381732173a0738073914390437051403132a084a743a7617587a3a273a073507387a175a182a1a471a371
private theorem box27686_28_gram2401_checked : box27686_28_gram2401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2400_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2401_run (by decide +kernel)

private def box27686_28_gram2402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2400_right.bind (run row27686Orientation.signs 19 0x85738621827381732173914387a15371403132a043a7617587a3a273a07375a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2402_run0 : Option (Grid 12) := box27686_28_gram2402_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2402_run0_eq : (box27686_28_gram2400_right.bind (run row27686Orientation.signs 19 0x85738621827381732173914387a15371403132a043a7617587a3a273a07375a182a1a471a371)) = box27686_28_gram2402_run0 := by decide +kernel

private theorem box27686_28_gram2402_run : box27686_28_gram2400_right.bind (run row27686Orientation.signs 19 0x85738621827381732173914387a15371403132a043a7617587a3a273a07375a182a1a471a371) = box27686_28_gram2402_run0 :=
  box27686_28_gram2402_run0_eq

private def box27686_28_gram2402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2402_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram2402_left : Option (Grid 12) := box27686_28_gram2402_leftRows.map Grid.ofRows
private theorem box27686_28_gram2402_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2402_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram2402_left := by decide +kernel

private def box27686_28_gram2402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2402_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram2402_right : Option (Grid 12) := box27686_28_gram2402_rightRows.map Grid.ofRows
private theorem box27686_28_gram2402_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2402_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram2402_right := by decide +kernel

private def box27686_28_gram2403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2402_left.bind (run row27686Orientation.signs 31 0x98b698739671973186217621984086b984a798b69675617587a382a380a3a27381732173985397539543914375a19571a4715471a3715371437197317621))).map Grid.toRows)
private def box27686_28_gram2403_run0 : Option (Grid 12) := box27686_28_gram2403_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2403_run0_eq : (box27686_28_gram2402_left.bind (run row27686Orientation.signs 31 0x98b698739671973186217621984086b984a798b69675617587a382a380a3a27381732173985397539543914375a19571a4715471a3715371437197317621)) = box27686_28_gram2403_run0 := by decide +kernel

private theorem box27686_28_gram2403_run : box27686_28_gram2402_left.bind (run row27686Orientation.signs 31 0x98b698739671973186217621984086b984a798b69675617587a382a380a3a27381732173985397539543914375a19571a4715471a3715371437197317621) = box27686_28_gram2403_run0 :=
  box27686_28_gram2403_run0_eq

def box27686_28_gram2403 : Tree 12 := .close 31 0x98b698739671973186217621984086b984a798b69675617587a382a380a3a27381732173985397539543914375a19571a4715471a3715371437197317621
private theorem box27686_28_gram2403_checked : box27686_28_gram2403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2402_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2403_run (by decide +kernel)

private def box27686_28_gram2404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2402_right.bind (run row27686Orientation.signs 21 0x96b898b69671973186217621984084a7617587a382a380a3a2732173a07391439043a471a37143717621))).map Grid.toRows)
private def box27686_28_gram2404_run0 : Option (Grid 12) := box27686_28_gram2404_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2404_run0_eq : (box27686_28_gram2402_right.bind (run row27686Orientation.signs 21 0x96b898b69671973186217621984084a7617587a382a380a3a2732173a07391439043a471a37143717621)) = box27686_28_gram2404_run0 := by decide +kernel

private theorem box27686_28_gram2404_run : box27686_28_gram2402_right.bind (run row27686Orientation.signs 21 0x96b898b69671973186217621984084a7617587a382a380a3a2732173a07391439043a471a37143717621) = box27686_28_gram2404_run0 :=
  box27686_28_gram2404_run0_eq

def box27686_28_gram2404 : Tree 12 := .close 21 0x96b898b69671973186217621984084a7617587a382a380a3a2732173a07391439043a471a37143717621
private theorem box27686_28_gram2404_checked : box27686_28_gram2404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2402_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2404_run (by decide +kernel)

def box27686_28_gram2402 : Tree 12 := .split 19 0x85738621827381732173914387a15371403132a043a7617587a3a273a07375a182a1a471a371 1 7 (-45441405010381) box27686_28_gram2403 box27686_28_gram2404
private theorem box27686_28_gram2402_checked : box27686_28_gram2402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2400_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2402_run box27686_28_gram2402_left_eq box27686_28_gram2402_right_eq box27686_28_gram2403_checked box27686_28_gram2404_checked

def box27686_28_gram2400 : Tree 12 := .split 18 0x762161752173762132a06175a2732173762132a09574a2732173a072a371537143717031 1 10 (135870877542342) box27686_28_gram2401 box27686_28_gram2402
private theorem box27686_28_gram2400_checked : box27686_28_gram2400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2399_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2400_run box27686_28_gram2400_left_eq box27686_28_gram2400_right_eq box27686_28_gram2401_checked box27686_28_gram2402_checked

private def box27686_28_gram2405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2399_right.bind (run row27686Orientation.signs 28 0x762132a06175a2732173762132a06175a2732173a07370519541973150314031762132a087a3a273217350739143a072a371537143717031))).map Grid.toRows)
private def box27686_28_gram2405_run0 : Option (Grid 12) := box27686_28_gram2405_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2405_run0_eq : (box27686_28_gram2399_right.bind (run row27686Orientation.signs 28 0x762132a06175a2732173762132a06175a2732173a07370519541973150314031762132a087a3a273217350739143a072a371537143717031)) = box27686_28_gram2405_run0 := by decide +kernel

private theorem box27686_28_gram2405_run : box27686_28_gram2399_right.bind (run row27686Orientation.signs 28 0x762132a06175a2732173762132a06175a2732173a07370519541973150314031762132a087a3a273217350739143a072a371537143717031) = box27686_28_gram2405_run0 :=
  box27686_28_gram2405_run0_eq

private def box27686_28_gram2405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2405_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2405_left : Option (Grid 12) := box27686_28_gram2405_leftRows.map Grid.ofRows
private theorem box27686_28_gram2405_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2405_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2405_left := by decide +kernel

private def box27686_28_gram2405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2405_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2405_right : Option (Grid 12) := box27686_28_gram2405_rightRows.map Grid.ofRows
private theorem box27686_28_gram2405_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2405_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2405_right := by decide +kernel

private def box27686_28_gram2406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2405_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371973186217621984086b996b898b68273817321738073975395439143967186715371403132a0984084a743a7617587a380a3a2738173a07380739753954387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2406_run0 : Option (Grid 12) := box27686_28_gram2406_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2406_run0_eq : (box27686_28_gram2405_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371973186217621984086b996b898b68273817321738073975395439143967186715371403132a0984084a743a7617587a380a3a2738173a07380739753954387a175a154a182a1a471a371)) = box27686_28_gram2406_run0 := by decide +kernel

private def box27686_28_gram2406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2406_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696716371973186217621984086b9))).map Grid.toRows)
private def box27686_28_gram2406_run32 : Option (Grid 12) := box27686_28_gram2406_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2406_run32_eq : (box27686_28_gram2406_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696716371973186217621984086b9)) = box27686_28_gram2406_run32 := by decide +kernel

private theorem box27686_28_gram2406_run : box27686_28_gram2405_left.bind (run row27686Orientation.signs 43 0x63b996b8b39898b696716371973186217621984086b996b898b68273817321738073975395439143967186715371403132a0984084a743a7617587a380a3a2738173a07380739753954387a175a154a182a1a471a371) = box27686_28_gram2406_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b696716371973186217621984086b996b898b68273817321738073975395439143967186715371403132a0984084a743a7617587a380a3a2738173a07380739753954387a175a154a182a1a471a371 box27686_28_gram2406_run0_eq (box27686_28_gram2406_run32_eq)

def box27686_28_gram2406 : Tree 12 := .close 43 0x63b996b8b39898b696716371973186217621984086b996b898b68273817321738073975395439143967186715371403132a0984084a743a7617587a380a3a2738173a07380739753954387a175a154a182a1a471a371
private theorem box27686_28_gram2406_checked : box27686_28_gram2406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2405_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2406_run (by decide +kernel)

private def box27686_28_gram2407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2405_right.bind (run row27686Orientation.signs 32 0xa273a263a653a382a6326371826186b963b996b8b39898b6617596718621762198a032a0a94086b996b821a798b6617582a3a27381732173807387a182a19671a0517051973150318621762198a032a0a94021a7617582a3a273827381732173a073807397539543914387a182a1537170514031762132a043a721a7617587a3a2738173a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram2407_run0 : Option (Grid 12) := box27686_28_gram2407_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2407_run0_eq : (box27686_28_gram2405_right.bind (run row27686Orientation.signs 32 0xa273a263a653a382a6326371826186b963b996b8b39898b6617596718621762198a032a0a94086b996b821a798b6617582a3a27381732173807387a182a19671a0517051973150318621762198a032a0a94021a7617582a3a273827381732173a073807397539543914387a182a1537170514031762132a043a721a7617587a3a2738173a073507387a175a154a1a471a371)) = box27686_28_gram2407_run0 := by decide +kernel

private def box27686_28_gram2407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2407_run0.bind (run row27686Orientation.signs 32 0xa273a263a653a382a6326371826186b963b996b8b39898b6617596718621762198a032a0a94086b996b821a798b6617582a3a27381732173807387a182a19671a0517051973150318621762198a032a0a940))).map Grid.toRows)
private def box27686_28_gram2407_run32 : Option (Grid 12) := box27686_28_gram2407_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2407_run32_eq : (box27686_28_gram2407_run0.bind (run row27686Orientation.signs 32 0xa273a263a653a382a6326371826186b963b996b8b39898b6617596718621762198a032a0a94086b996b821a798b6617582a3a27381732173807387a182a19671a0517051973150318621762198a032a0a940)) = box27686_28_gram2407_run32 := by decide +kernel

private def box27686_28_gram2407_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2407_run32.bind (run row27686Orientation.signs 9 0xa273a263a653a382a6326371826186b963b9))).map Grid.toRows)
private def box27686_28_gram2407_run64 : Option (Grid 12) := box27686_28_gram2407_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2407_run64_eq : (box27686_28_gram2407_run32.bind (run row27686Orientation.signs 9 0xa273a263a653a382a6326371826186b963b9)) = box27686_28_gram2407_run64 := by decide +kernel

private theorem box27686_28_gram2407_run : box27686_28_gram2405_right.bind (run row27686Orientation.signs 73 0xa273a263a653a382a6326371826186b963b996b8b39898b6617596718621762198a032a0a94086b996b821a798b6617582a3a27381732173807387a182a19671a0517051973150318621762198a032a0a94021a7617582a3a273827381732173a073807397539543914387a182a1537170514031762132a043a721a7617587a3a2738173a073507387a175a154a1a471a371) = box27686_28_gram2407_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xa273a263a653a382a6326371826186b963b996b8b39898b6617596718621762198a032a0a94086b996b821a798b6617582a3a27381732173807387a182a19671a0517051973150318621762198a032a0a94021a7617582a3a273827381732173a073807397539543914387a182a1537170514031762132a043a721a7617587a3a2738173a073507387a175a154a1a471a371 box27686_28_gram2407_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xa273a263a653a382a6326371826186b963b996b8b39898b6617596718621762198a032a0a94086b996b821a798b6617582a3a27381732173807387a182a19671a0517051973150318621762198a032a0a940 box27686_28_gram2407_run32_eq (box27686_28_gram2407_run64_eq))

def box27686_28_gram2407 : Tree 12 := .close 73 0xa273a263a653a382a6326371826186b963b996b8b39898b6617596718621762198a032a0a94086b996b821a798b6617582a3a27381732173807387a182a19671a0517051973150318621762198a032a0a94021a7617582a3a273827381732173a073807397539543914387a182a1537170514031762132a043a721a7617587a3a2738173a073507387a175a154a1a471a371
private theorem box27686_28_gram2407_checked : box27686_28_gram2407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2405_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2407_run (by decide +kernel)

def box27686_28_gram2405 : Tree 12 := .split 28 0x762132a06175a2732173762132a06175a2732173a07370519541973150314031762132a087a3a273217350739143a072a371537143717031 1 10 (135870877542342) box27686_28_gram2406 box27686_28_gram2407
private theorem box27686_28_gram2405_checked : box27686_28_gram2405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2399_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2405_run box27686_28_gram2405_left_eq box27686_28_gram2405_right_eq box27686_28_gram2406_checked box27686_28_gram2407_checked

def box27686_28_gram2399 : Tree 12 := .split 15 0x61a5a65376536352527332a0a273a073537132706372a07275a1a3717031 3 7 (62122013767611) box27686_28_gram2400 box27686_28_gram2405
private theorem box27686_28_gram2399_checked : box27686_28_gram2399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2398_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2399_run box27686_28_gram2399_left_eq box27686_28_gram2399_right_eq box27686_28_gram2400_checked box27686_28_gram2405_checked

private def box27686_28_gram2408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2398_right.bind (run row27686Orientation.signs 20 0x32a0a27361a5a653765363526320321052732173a073a072607275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_28_gram2408_run0 : Option (Grid 12) := box27686_28_gram2408_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2408_run0_eq : (box27686_28_gram2398_right.bind (run row27686Orientation.signs 20 0x32a0a27361a5a653765363526320321052732173a073a072607275a1a4715471a371537143717031)) = box27686_28_gram2408_run0 := by decide +kernel

private theorem box27686_28_gram2408_run : box27686_28_gram2398_right.bind (run row27686Orientation.signs 20 0x32a0a27361a5a653765363526320321052732173a073a072607275a1a4715471a371537143717031) = box27686_28_gram2408_run0 :=
  box27686_28_gram2408_run0_eq

private def box27686_28_gram2408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2408_run0 0 0 3 7 (62122013767611) false).map Grid.toRows)
private def box27686_28_gram2408_left : Option (Grid 12) := box27686_28_gram2408_leftRows.map Grid.ofRows
private theorem box27686_28_gram2408_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2408_run0 0 0 3 7 (62122013767611) false = box27686_28_gram2408_left := by decide +kernel

private def box27686_28_gram2408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2408_run0 0 0 3 7 (62122013767611) true).map Grid.toRows)
private def box27686_28_gram2408_right : Option (Grid 12) := box27686_28_gram2408_rightRows.map Grid.ofRows
private theorem box27686_28_gram2408_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2408_run0 0 0 3 7 (62122013767611) true = box27686_28_gram2408_right := by decide +kernel

private def box27686_28_gram2409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2408_left.bind (run row27686Orientation.signs 20 0x7621217332a0a9406175a2739731762132a0a27321739143403132a043a787a3a073a072a3717031))).map Grid.toRows)
private def box27686_28_gram2409_run0 : Option (Grid 12) := box27686_28_gram2409_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2409_run0_eq : (box27686_28_gram2408_left.bind (run row27686Orientation.signs 20 0x7621217332a0a9406175a2739731762132a0a27321739143403132a043a787a3a073a072a3717031)) = box27686_28_gram2409_run0 := by decide +kernel

private theorem box27686_28_gram2409_run : box27686_28_gram2408_left.bind (run row27686Orientation.signs 20 0x7621217332a0a9406175a2739731762132a0a27321739143403132a043a787a3a073a072a3717031) = box27686_28_gram2409_run0 :=
  box27686_28_gram2409_run0_eq

private def box27686_28_gram2409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2409_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2409_left : Option (Grid 12) := box27686_28_gram2409_leftRows.map Grid.ofRows
private theorem box27686_28_gram2409_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2409_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2409_left := by decide +kernel

private def box27686_28_gram2409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2409_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2409_right : Option (Grid 12) := box27686_28_gram2409_rightRows.map Grid.ofRows
private theorem box27686_28_gram2409_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2409_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2409_right := by decide +kernel

private def box27686_28_gram2410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2409_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b66475617590a36052967186217621a940984086b996b884a798b6617582a390a3217387a196718621762132a0a940984086b996b884a798b6617582a390a3a273527381732173807387a19671a05150318621762132a0a940984084a782a390a3a27382738173217380735073975387a153719541534132a0a940617587a390a3a2738173a07387a175a154a182a1a371))).map Grid.toRows)
private def box27686_28_gram2410_run0 : Option (Grid 12) := box27686_28_gram2410_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2410_run0_eq : (box27686_28_gram2409_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b66475617590a36052967186217621a940984086b996b884a798b6617582a390a3217387a196718621762132a0a940984086b996b884a798b6617582a390a3a273527381732173807387a19671a05150318621762132a0a940984084a782a390a3a27382738173217380735073975387a153719541534132a0a940617587a390a3a2738173a07387a175a154a182a1a371)) = box27686_28_gram2410_run0 := by decide +kernel

private def box27686_28_gram2410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2410_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b66475617590a36052967186217621a940984086b996b884a798b6617582a390a3217387a196718621762132a0a940984086b996b884a798b6617582a390a3a273527381732173807387a19671a0515031))).map Grid.toRows)
private def box27686_28_gram2410_run32 : Option (Grid 12) := box27686_28_gram2410_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2410_run32_eq : (box27686_28_gram2410_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b66475617590a36052967186217621a940984086b996b884a798b6617582a390a3217387a196718621762132a0a940984086b996b884a798b6617582a390a3a273527381732173807387a19671a0515031)) = box27686_28_gram2410_run32 := by decide +kernel

private def box27686_28_gram2410_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2410_run32.bind (run row27686Orientation.signs 14 0x6431649063b996b8b39898b66475617590a36052967186217621a940))).map Grid.toRows)
private def box27686_28_gram2410_run64 : Option (Grid 12) := box27686_28_gram2410_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2410_run64_eq : (box27686_28_gram2410_run32.bind (run row27686Orientation.signs 14 0x6431649063b996b8b39898b66475617590a36052967186217621a940)) = box27686_28_gram2410_run64 := by decide +kernel

private theorem box27686_28_gram2410_run : box27686_28_gram2409_left.bind (run row27686Orientation.signs 78 0x6431649063b996b8b39898b66475617590a36052967186217621a940984086b996b884a798b6617582a390a3217387a196718621762132a0a940984086b996b884a798b6617582a390a3a273527381732173807387a19671a05150318621762132a0a940984084a782a390a3a27382738173217380735073975387a153719541534132a0a940617587a390a3a2738173a07387a175a154a182a1a371) = box27686_28_gram2410_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x6431649063b996b8b39898b66475617590a36052967186217621a940984086b996b884a798b6617582a390a3217387a196718621762132a0a940984086b996b884a798b6617582a390a3a273527381732173807387a19671a05150318621762132a0a940984084a782a390a3a27382738173217380735073975387a153719541534132a0a940617587a390a3a2738173a07387a175a154a182a1a371 box27686_28_gram2410_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x6431649063b996b8b39898b66475617590a36052967186217621a940984086b996b884a798b6617582a390a3217387a196718621762132a0a940984086b996b884a798b6617582a390a3a273527381732173807387a19671a0515031 box27686_28_gram2410_run32_eq (box27686_28_gram2410_run64_eq))

def box27686_28_gram2410 : Tree 12 := .close 78 0x6431649063b996b8b39898b66475617590a36052967186217621a940984086b996b884a798b6617582a390a3217387a196718621762132a0a940984086b996b884a798b6617582a390a3a273527381732173807387a19671a05150318621762132a0a940984084a782a390a3a27382738173217380735073975387a153719541534132a0a940617587a390a3a2738173a07387a175a154a182a1a371
private theorem box27686_28_gram2410_checked : box27686_28_gram2410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2409_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2410_run (by decide +kernel)

private def box27686_28_gram2411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2409_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b6617582a3a273217398a2a37282a196718621762192a032a0a94021a7617582a390a3a2738273817321739753a372a05195419731503132a0a94087a3a2739143a37287a153715341403132a043a7a273a073507375a154a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2411_run0 : Option (Grid 12) := box27686_28_gram2411_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2411_run0_eq : (box27686_28_gram2409_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b6617582a3a273217398a2a37282a196718621762192a032a0a94021a7617582a390a3a2738273817321739753a372a05195419731503132a0a94087a3a2739143a37287a153715341403132a043a7a273a073507375a154a182a1a471a371)) = box27686_28_gram2411_run0 := by decide +kernel

private def box27686_28_gram2411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2411_run0.bind (run row27686Orientation.signs 22 0x81628132826186b996b821a798b6617582a3a273217398a2a37282a196718621762192a032a0a94021a76175))).map Grid.toRows)
private def box27686_28_gram2411_run32 : Option (Grid 12) := box27686_28_gram2411_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2411_run32_eq : (box27686_28_gram2411_run0.bind (run row27686Orientation.signs 22 0x81628132826186b996b821a798b6617582a3a273217398a2a37282a196718621762192a032a0a94021a76175)) = box27686_28_gram2411_run32 := by decide +kernel

private theorem box27686_28_gram2411_run : box27686_28_gram2409_right.bind (run row27686Orientation.signs 54 0x81628132826186b996b821a798b6617582a3a273217398a2a37282a196718621762192a032a0a94021a7617582a390a3a2738273817321739753a372a05195419731503132a0a94087a3a2739143a37287a153715341403132a043a7a273a073507375a154a182a1a471a371) = box27686_28_gram2411_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x81628132826186b996b821a798b6617582a3a273217398a2a37282a196718621762192a032a0a94021a7617582a390a3a2738273817321739753a372a05195419731503132a0a94087a3a2739143a37287a153715341403132a043a7a273a073507375a154a182a1a471a371 box27686_28_gram2411_run0_eq (box27686_28_gram2411_run32_eq)

def box27686_28_gram2411 : Tree 12 := .close 54 0x81628132826186b996b821a798b6617582a3a273217398a2a37282a196718621762192a032a0a94021a7617582a390a3a2738273817321739753a372a05195419731503132a0a94087a3a2739143a37287a153715341403132a043a7a273a073507375a154a182a1a471a371
private theorem box27686_28_gram2411_checked : box27686_28_gram2411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2409_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2411_run (by decide +kernel)

def box27686_28_gram2409 : Tree 12 := .split 20 0x7621217332a0a9406175a2739731762132a0a27321739143403132a043a787a3a073a072a3717031 1 10 (135870877542342) box27686_28_gram2410 box27686_28_gram2411
private theorem box27686_28_gram2409_checked : box27686_28_gram2409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2408_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2409_run box27686_28_gram2409_left_eq box27686_28_gram2409_right_eq box27686_28_gram2410_checked box27686_28_gram2411_checked

private def box27686_28_gram2412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2408_right.bind (run row27686Orientation.signs 32 0x96b898b68621984096b884a782a798b68173807387a186217621984096b884a782a798b687a382a3a273817321738073a37287a1967196b898b661758621762132a0a940984084a782a721a7617587a382a3a27381732173a0738073a37287a19671762132a0617587a3a27381732173a073a37287a1762132a0617587a3a273827381732173a0739753a3729541973132a087a3a273a0739143a37253414031762132a043a7a2732173a073a072a37143717031))).map Grid.toRows)
private def box27686_28_gram2412_run0 : Option (Grid 12) := box27686_28_gram2412_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2412_run0_eq : (box27686_28_gram2408_right.bind (run row27686Orientation.signs 32 0x96b898b68621984096b884a782a798b68173807387a186217621984096b884a782a798b687a382a3a273817321738073a37287a1967196b898b661758621762132a0a940984084a782a721a7617587a382a3a27381732173a0738073a37287a19671762132a0617587a3a27381732173a073a37287a1762132a0617587a3a273827381732173a0739753a3729541973132a087a3a273a0739143a37253414031762132a043a7a2732173a073a072a37143717031)) = box27686_28_gram2412_run0 := by decide +kernel

private def box27686_28_gram2412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2412_run0.bind (run row27686Orientation.signs 32 0x96b898b68621984096b884a782a798b68173807387a186217621984096b884a782a798b687a382a3a273817321738073a37287a1967196b898b661758621762132a0a940984084a782a721a7617587a382a3a27381732173a0738073a37287a19671762132a0617587a3a27381732173a073a372))).map Grid.toRows)
private def box27686_28_gram2412_run32 : Option (Grid 12) := box27686_28_gram2412_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2412_run32_eq : (box27686_28_gram2412_run0.bind (run row27686Orientation.signs 32 0x96b898b68621984096b884a782a798b68173807387a186217621984096b884a782a798b687a382a3a273817321738073a37287a1967196b898b661758621762132a0a940984084a782a721a7617587a382a3a27381732173a0738073a37287a19671762132a0617587a3a27381732173a073a372)) = box27686_28_gram2412_run32 := by decide +kernel

private def box27686_28_gram2412_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2412_run32.bind (run row27686Orientation.signs 26 0x96b898b68621984096b884a782a798b68173807387a186217621984096b884a782a798b687a382a3a273817321738073a37287a1))).map Grid.toRows)
private def box27686_28_gram2412_run64 : Option (Grid 12) := box27686_28_gram2412_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2412_run64_eq : (box27686_28_gram2412_run32.bind (run row27686Orientation.signs 26 0x96b898b68621984096b884a782a798b68173807387a186217621984096b884a782a798b687a382a3a273817321738073a37287a1)) = box27686_28_gram2412_run64 := by decide +kernel

private theorem box27686_28_gram2412_run : box27686_28_gram2408_right.bind (run row27686Orientation.signs 90 0x96b898b68621984096b884a782a798b68173807387a186217621984096b884a782a798b687a382a3a273817321738073a37287a1967196b898b661758621762132a0a940984084a782a721a7617587a382a3a27381732173a0738073a37287a19671762132a0617587a3a27381732173a073a37287a1762132a0617587a3a273827381732173a0739753a3729541973132a087a3a273a0739143a37253414031762132a043a7a2732173a073a072a37143717031) = box27686_28_gram2412_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x96b898b68621984096b884a782a798b68173807387a186217621984096b884a782a798b687a382a3a273817321738073a37287a1967196b898b661758621762132a0a940984084a782a721a7617587a382a3a27381732173a0738073a37287a19671762132a0617587a3a27381732173a073a37287a1762132a0617587a3a273827381732173a0739753a3729541973132a087a3a273a0739143a37253414031762132a043a7a2732173a073a072a37143717031 box27686_28_gram2412_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x96b898b68621984096b884a782a798b68173807387a186217621984096b884a782a798b687a382a3a273817321738073a37287a1967196b898b661758621762132a0a940984084a782a721a7617587a382a3a27381732173a0738073a37287a19671762132a0617587a3a27381732173a073a372 box27686_28_gram2412_run32_eq (box27686_28_gram2412_run64_eq))

private def box27686_28_gram2412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2412_run64 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2412_left : Option (Grid 12) := box27686_28_gram2412_leftRows.map Grid.ofRows
private theorem box27686_28_gram2412_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2412_run64 0 0 1 10 (135870877542342) false = box27686_28_gram2412_left := by decide +kernel

private def box27686_28_gram2412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2412_run64 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2412_right : Option (Grid 12) := box27686_28_gram2412_rightRows.map Grid.ofRows
private theorem box27686_28_gram2412_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2412_run64 0 0 1 10 (135870877542342) true = box27686_28_gram2412_right := by decide +kernel

private def box27686_28_gram2413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2412_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a65398a2a38263718261862192a032a086b963b996b8b39898b69675617592838173975353719541534186217621984096b884a782a721a798b69675617587a382a3a2738173a07387a175a154a1a371))).map Grid.toRows)
private def box27686_28_gram2413_run0 : Option (Grid 12) := box27686_28_gram2413_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2413_run0_eq : (box27686_28_gram2412_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a65398a2a38263718261862192a032a086b963b996b8b39898b69675617592838173975353719541534186217621984096b884a782a721a798b69675617587a382a3a2738173a07387a175a154a1a371)) = box27686_28_gram2413_run0 := by decide +kernel

private def box27686_28_gram2413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2413_run0.bind (run row27686Orientation.signs 11 0x63a996b898b6a65398a2a38263718261862192a032a0))).map Grid.toRows)
private def box27686_28_gram2413_run32 : Option (Grid 12) := box27686_28_gram2413_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2413_run32_eq : (box27686_28_gram2413_run0.bind (run row27686Orientation.signs 11 0x63a996b898b6a65398a2a38263718261862192a032a0)) = box27686_28_gram2413_run32 := by decide +kernel

private theorem box27686_28_gram2413_run : box27686_28_gram2412_left.bind (run row27686Orientation.signs 43 0x63a996b898b6a65398a2a38263718261862192a032a086b963b996b8b39898b69675617592838173975353719541534186217621984096b884a782a721a798b69675617587a382a3a2738173a07387a175a154a1a371) = box27686_28_gram2413_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63a996b898b6a65398a2a38263718261862192a032a086b963b996b8b39898b69675617592838173975353719541534186217621984096b884a782a721a798b69675617587a382a3a2738173a07387a175a154a1a371 box27686_28_gram2413_run0_eq (box27686_28_gram2413_run32_eq)

def box27686_28_gram2413 : Tree 12 := .close 43 0x63a996b898b6a65398a2a38263718261862192a032a086b963b996b8b39898b69675617592838173975353719541534186217621984096b884a782a721a798b69675617587a382a3a2738173a07387a175a154a1a371
private theorem box27686_28_gram2413_checked : box27686_28_gram2413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2412_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2413_run (by decide +kernel)

private def box27686_28_gram2414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2412_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759753954353719541534186217621632132a0984086b996b884a743a782a732a721a798b69675617587a382a390a3a2738173a0739753954387a175a154a180a1a371))).map Grid.toRows)
private def box27686_28_gram2414_run0 : Option (Grid 12) := box27686_28_gram2414_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2414_run0_eq : (box27686_28_gram2412_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759753954353719541534186217621632132a0984086b996b884a743a782a732a721a798b69675617587a382a390a3a2738173a0739753954387a175a154a180a1a371)) = box27686_28_gram2414_run0 := by decide +kernel

private def box27686_28_gram2414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2414_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696759753))).map Grid.toRows)
private def box27686_28_gram2414_run32 : Option (Grid 12) := box27686_28_gram2414_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2414_run32_eq : (box27686_28_gram2414_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696759753)) = box27686_28_gram2414_run32 := by decide +kernel

private theorem box27686_28_gram2414_run : box27686_28_gram2412_right.bind (run row27686Orientation.signs 38 0x63b996b8b39898b696759753954353719541534186217621632132a0984086b996b884a743a782a732a721a798b69675617587a382a390a3a2738173a0739753954387a175a154a180a1a371) = box27686_28_gram2414_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b696759753954353719541534186217621632132a0984086b996b884a743a782a732a721a798b69675617587a382a390a3a2738173a0739753954387a175a154a180a1a371 box27686_28_gram2414_run0_eq (box27686_28_gram2414_run32_eq)

def box27686_28_gram2414 : Tree 12 := .close 38 0x63b996b8b39898b696759753954353719541534186217621632132a0984086b996b884a743a782a732a721a798b69675617587a382a390a3a2738173a0739753954387a175a154a180a1a371
private theorem box27686_28_gram2414_checked : box27686_28_gram2414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2412_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2414_run (by decide +kernel)

def box27686_28_gram2412 : Tree 12 := .split 90 0x96b898b68621984096b884a782a798b68173807387a186217621984096b884a782a798b687a382a3a273817321738073a37287a1967196b898b661758621762132a0a940984084a782a721a7617587a382a3a27381732173a0738073a37287a19671762132a0617587a3a27381732173a073a37287a1762132a0617587a3a273827381732173a0739753a3729541973132a087a3a273a0739143a37253414031762132a043a7a2732173a073a072a37143717031 1 10 (135870877542342) box27686_28_gram2413 box27686_28_gram2414
private theorem box27686_28_gram2412_checked : box27686_28_gram2412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2408_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2412_run box27686_28_gram2412_left_eq box27686_28_gram2412_right_eq box27686_28_gram2413_checked box27686_28_gram2414_checked

def box27686_28_gram2408 : Tree 12 := .split 20 0x32a0a27361a5a653765363526320321052732173a073a072607275a1a4715471a371537143717031 3 7 (62122013767611) box27686_28_gram2409 box27686_28_gram2412
private theorem box27686_28_gram2408_checked : box27686_28_gram2408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2398_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2408_run box27686_28_gram2408_left_eq box27686_28_gram2408_right_eq box27686_28_gram2409_checked box27686_28_gram2412_checked

def box27686_28_gram2398 : Tree 12 := .split 10 0x321043a721737653637275a154a1a471a3712130 1 7 (-39887057426491) box27686_28_gram2399 box27686_28_gram2408
theorem box27686_28_gram2398_checked : box27686_28_gram2398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2386_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2398_run box27686_28_gram2398_left_eq box27686_28_gram2398_right_eq box27686_28_gram2399_checked box27686_28_gram2408_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
