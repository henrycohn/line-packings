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
private def box27686_30_gram2694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2693_left.bind (run row27686Orientation.signs 7 0x61a5a65376536352527375a15371))).map Grid.toRows)
private def box27686_30_gram2694_run0 : Option (Grid 12) := box27686_30_gram2694_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2694_run0_eq : (box27686_30_gram2693_left.bind (run row27686Orientation.signs 7 0x61a5a65376536352527375a15371)) = box27686_30_gram2694_run0 := by decide +kernel

private theorem box27686_30_gram2694_run : box27686_30_gram2693_left.bind (run row27686Orientation.signs 7 0x61a5a65376536352527375a15371) = box27686_30_gram2694_run0 :=
  box27686_30_gram2694_run0_eq

private def box27686_30_gram2694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2694_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2694_left : Option (Grid 12) := box27686_30_gram2694_leftRows.map Grid.ofRows
private theorem box27686_30_gram2694_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2694_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2694_left := by decide +kernel

private def box27686_30_gram2694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2694_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2694_right : Option (Grid 12) := box27686_30_gram2694_rightRows.map Grid.ofRows
private theorem box27686_30_gram2694_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2694_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2694_right := by decide +kernel

private def box27686_30_gram2695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2694_left.bind (run row27686Orientation.signs 2 0x43717031))).map Grid.toRows)
private def box27686_30_gram2695_run0 : Option (Grid 12) := box27686_30_gram2695_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2695_run0_eq : (box27686_30_gram2694_left.bind (run row27686Orientation.signs 2 0x43717031)) = box27686_30_gram2695_run0 := by decide +kernel

private theorem box27686_30_gram2695_run : box27686_30_gram2694_left.bind (run row27686Orientation.signs 2 0x43717031) = box27686_30_gram2695_run0 :=
  box27686_30_gram2695_run0_eq

private def box27686_30_gram2695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2695_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2695_left : Option (Grid 12) := box27686_30_gram2695_leftRows.map Grid.ofRows
private theorem box27686_30_gram2695_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2695_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2695_left := by decide +kernel

private def box27686_30_gram2695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2695_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2695_right : Option (Grid 12) := box27686_30_gram2695_rightRows.map Grid.ofRows
private theorem box27686_30_gram2695_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2695_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2695_right := by decide +kernel

private def box27686_30_gram2696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2695_left.bind (run row27686Orientation.signs 32 0x617582732173762132a06175a273217382a1a051762132a09840a273217380735073a051705132a0a2735073a051705132a0a27332a084a78173507387a1a051705150318573a273817350739143904387a15371403143a7957487a375a1a471a371))).map Grid.toRows)
private def box27686_30_gram2696_run0 : Option (Grid 12) := box27686_30_gram2696_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2696_run0_eq : (box27686_30_gram2695_left.bind (run row27686Orientation.signs 32 0x617582732173762132a06175a273217382a1a051762132a09840a273217380735073a051705132a0a2735073a051705132a0a27332a084a78173507387a1a051705150318573a273817350739143904387a15371403143a7957487a375a1a471a371)) = box27686_30_gram2696_run0 := by decide +kernel

private def box27686_30_gram2696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2696_run0.bind (run row27686Orientation.signs 17 0x617582732173762132a06175a273217382a1a051762132a09840a273217380735073))).map Grid.toRows)
private def box27686_30_gram2696_run32 : Option (Grid 12) := box27686_30_gram2696_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2696_run32_eq : (box27686_30_gram2696_run0.bind (run row27686Orientation.signs 17 0x617582732173762132a06175a273217382a1a051762132a09840a273217380735073)) = box27686_30_gram2696_run32 := by decide +kernel

private theorem box27686_30_gram2696_run : box27686_30_gram2695_left.bind (run row27686Orientation.signs 49 0x617582732173762132a06175a273217382a1a051762132a09840a273217380735073a051705132a0a2735073a051705132a0a27332a084a78173507387a1a051705150318573a273817350739143904387a15371403143a7957487a375a1a471a371) = box27686_30_gram2696_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x617582732173762132a06175a273217382a1a051762132a09840a273217380735073a051705132a0a2735073a051705132a0a27332a084a78173507387a1a051705150318573a273817350739143904387a15371403143a7957487a375a1a471a371 box27686_30_gram2696_run0_eq (box27686_30_gram2696_run32_eq)

private def box27686_30_gram2696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2696_run32 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2696_left : Option (Grid 12) := box27686_30_gram2696_leftRows.map Grid.ofRows
private theorem box27686_30_gram2696_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2696_run32 0 0 1 7 (-46305293228487) false = box27686_30_gram2696_left := by decide +kernel

private def box27686_30_gram2696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2696_run32 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2696_right : Option (Grid 12) := box27686_30_gram2696_rightRows.map Grid.ofRows
private theorem box27686_30_gram2696_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2696_run32 0 0 1 7 (-46305293228487) true = box27686_30_gram2696_right := by decide +kernel

private def box27686_30_gram2697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2696_left.bind (run row27686Orientation.signs 32 0x409898b6807398439671847170519731903186217621984086b984a798b69675617587a382a381732173985397539543914375a196719571a4715471a37153714371973186217621))).map Grid.toRows)
private def box27686_30_gram2697_run0 : Option (Grid 12) := box27686_30_gram2697_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2697_run0_eq : (box27686_30_gram2696_left.bind (run row27686Orientation.signs 32 0x409898b6807398439671847170519731903186217621984086b984a798b69675617587a382a381732173985397539543914375a196719571a4715471a37153714371973186217621)) = box27686_30_gram2697_run0 := by decide +kernel

private def box27686_30_gram2697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2697_run0.bind (run row27686Orientation.signs 4 0x409898b680739843))).map Grid.toRows)
private def box27686_30_gram2697_run32 : Option (Grid 12) := box27686_30_gram2697_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2697_run32_eq : (box27686_30_gram2697_run0.bind (run row27686Orientation.signs 4 0x409898b680739843)) = box27686_30_gram2697_run32 := by decide +kernel

private theorem box27686_30_gram2697_run : box27686_30_gram2696_left.bind (run row27686Orientation.signs 36 0x409898b6807398439671847170519731903186217621984086b984a798b69675617587a382a381732173985397539543914375a196719571a4715471a37153714371973186217621) = box27686_30_gram2697_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x409898b6807398439671847170519731903186217621984086b984a798b69675617587a382a381732173985397539543914375a196719571a4715471a37153714371973186217621 box27686_30_gram2697_run0_eq (box27686_30_gram2697_run32_eq)

def box27686_30_gram2697 : Tree 12 := .close 36 0x409898b6807398439671847170519731903186217621984086b984a798b69675617587a382a381732173985397539543914375a196719571a4715471a37153714371973186217621
private theorem box27686_30_gram2697_checked : box27686_30_gram2697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2696_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2697_run (by decide +kernel)

private def box27686_30_gram2698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2696_right.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b984a798b6617587a382a380a3a27381732173a073807391439043a07287a175a19671a471a37143719731703186217621))).map Grid.toRows)
private def box27686_30_gram2698_run0 : Option (Grid 12) := box27686_30_gram2698_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2698_run0_eq : (box27686_30_gram2696_right.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b984a798b6617587a382a380a3a27381732173a073807391439043a07287a175a19671a471a37143719731703186217621)) = box27686_30_gram2698_run0 := by decide +kernel

private theorem box27686_30_gram2698_run : box27686_30_gram2696_right.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b984a798b6617587a382a380a3a27381732173a073807391439043a07287a175a19671a471a37143719731703186217621) = box27686_30_gram2698_run0 :=
  box27686_30_gram2698_run0_eq

def box27686_30_gram2698 : Tree 12 := .close 32 0x96b898b69671973186217621984086b984a798b6617587a382a380a3a27381732173a073807391439043a07287a175a19671a471a37143719731703186217621
private theorem box27686_30_gram2698_checked : box27686_30_gram2698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2696_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2698_run (by decide +kernel)

def box27686_30_gram2696 : Tree 12 := .split 49 0x617582732173762132a06175a273217382a1a051762132a09840a273217380735073a051705132a0a2735073a051705132a0a27332a084a78173507387a1a051705150318573a273817350739143904387a15371403143a7957487a375a1a471a371 1 7 (-46305293228487) box27686_30_gram2697 box27686_30_gram2698
private theorem box27686_30_gram2696_checked : box27686_30_gram2696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2695_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2696_run box27686_30_gram2696_left_eq box27686_30_gram2696_right_eq box27686_30_gram2697_checked box27686_30_gram2698_checked

private def box27686_30_gram2699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2695_right.bind (run row27686Orientation.signs 27 0x827332a061a5a2738173217387a182a1a051a62132a0a273817321735073a051705150315371403132a087a3a273a073507375a1a371))).map Grid.toRows)
private def box27686_30_gram2699_run0 : Option (Grid 12) := box27686_30_gram2699_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2699_run0_eq : (box27686_30_gram2695_right.bind (run row27686Orientation.signs 27 0x827332a061a5a2738173217387a182a1a051a62132a0a273817321735073a051705150315371403132a087a3a273a073507375a1a371)) = box27686_30_gram2699_run0 := by decide +kernel

private theorem box27686_30_gram2699_run : box27686_30_gram2695_right.bind (run row27686Orientation.signs 27 0x827332a061a5a2738173217387a182a1a051a62132a0a273817321735073a051705150315371403132a087a3a273a073507375a1a371) = box27686_30_gram2699_run0 :=
  box27686_30_gram2699_run0_eq

private def box27686_30_gram2699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2699_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2699_left : Option (Grid 12) := box27686_30_gram2699_leftRows.map Grid.ofRows
private theorem box27686_30_gram2699_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2699_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2699_left := by decide +kernel

private def box27686_30_gram2699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2699_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2699_right : Option (Grid 12) := box27686_30_gram2699_rightRows.map Grid.ofRows
private theorem box27686_30_gram2699_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2699_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2699_right := by decide +kernel

private def box27686_30_gram2700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2699_left.bind (run row27686Orientation.signs 24 0x86b996b898b698739671867197317621984084a7617587a380a32173a07380739143904375a1a471a371437170517621))).map Grid.toRows)
private def box27686_30_gram2700_run0 : Option (Grid 12) := box27686_30_gram2700_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2700_run0_eq : (box27686_30_gram2699_left.bind (run row27686Orientation.signs 24 0x86b996b898b698739671867197317621984084a7617587a380a32173a07380739143904375a1a471a371437170517621)) = box27686_30_gram2700_run0 := by decide +kernel

private theorem box27686_30_gram2700_run : box27686_30_gram2699_left.bind (run row27686Orientation.signs 24 0x86b996b898b698739671867197317621984084a7617587a380a32173a07380739143904375a1a471a371437170517621) = box27686_30_gram2700_run0 :=
  box27686_30_gram2700_run0_eq

def box27686_30_gram2700 : Tree 12 := .close 24 0x86b996b898b698739671867197317621984084a7617587a380a32173a07380739143904375a1a471a371437170517621
private theorem box27686_30_gram2700_checked : box27686_30_gram2700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2699_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2700_run (by decide +kernel)

private def box27686_30_gram2701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2699_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a56175b19398a2b162b78196718261a6218621762192a0a94086b998b66175b794b38490a3b193a273827381732173a0739853954387a182a196719571547153717051973140318621762132a0a94084a7617587a38573a27381732173a073507391439043a07287a175a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_30_gram2701_run0 : Option (Grid 12) := box27686_30_gram2701_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2701_run0_eq : (box27686_30_gram2699_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a56175b19398a2b162b78196718261a6218621762192a0a94086b998b66175b794b38490a3b193a273827381732173a0739853954387a182a196719571547153717051973140318621762132a0a94084a7617587a38573a27381732173a073507391439043a07287a175a1a471a3715371437170317621)) = box27686_30_gram2701_run0 := by decide +kernel

private def box27686_30_gram2701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2701_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a56175b19398a2b162b78196718261a6218621762192a0a94086b998b66175b794b38490a3b193a273827381732173a0739853954387a1))).map Grid.toRows)
private def box27686_30_gram2701_run32 : Option (Grid 12) := box27686_30_gram2701_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2701_run32_eq : (box27686_30_gram2701_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a56175b19398a2b162b78196718261a6218621762192a0a94086b998b66175b794b38490a3b193a273827381732173a0739853954387a1)) = box27686_30_gram2701_run32 := by decide +kernel

private def box27686_30_gram2701_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2701_run32.bind (run row27686Orientation.signs 1 0x61b8))).map Grid.toRows)
private def box27686_30_gram2701_run64 : Option (Grid 12) := box27686_30_gram2701_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2701_run64_eq : (box27686_30_gram2701_run32.bind (run row27686Orientation.signs 1 0x61b8)) = box27686_30_gram2701_run64 := by decide +kernel

private theorem box27686_30_gram2701_run : box27686_30_gram2699_right.bind (run row27686Orientation.signs 65 0x61b8b19898b681b6b17661a56175b19398a2b162b78196718261a6218621762192a0a94086b998b66175b794b38490a3b193a273827381732173a0739853954387a182a196719571547153717051973140318621762132a0a94084a7617587a38573a27381732173a073507391439043a07287a175a1a471a3715371437170317621) = box27686_30_gram2701_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x61b8b19898b681b6b17661a56175b19398a2b162b78196718261a6218621762192a0a94086b998b66175b794b38490a3b193a273827381732173a0739853954387a182a196719571547153717051973140318621762132a0a94084a7617587a38573a27381732173a073507391439043a07287a175a1a471a3715371437170317621 box27686_30_gram2701_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x61b8b19898b681b6b17661a56175b19398a2b162b78196718261a6218621762192a0a94086b998b66175b794b38490a3b193a273827381732173a0739853954387a1 box27686_30_gram2701_run32_eq (box27686_30_gram2701_run64_eq))

def box27686_30_gram2701 : Tree 12 := .close 65 0x61b8b19898b681b6b17661a56175b19398a2b162b78196718261a6218621762192a0a94086b998b66175b794b38490a3b193a273827381732173a0739853954387a182a196719571547153717051973140318621762132a0a94084a7617587a38573a27381732173a073507391439043a07287a175a1a471a3715371437170317621
private theorem box27686_30_gram2701_checked : box27686_30_gram2701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2699_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2701_run (by decide +kernel)

def box27686_30_gram2699 : Tree 12 := .split 27 0x827332a061a5a2738173217387a182a1a051a62132a0a273817321735073a051705150315371403132a087a3a273a073507375a1a371 1 7 (-46305293228487) box27686_30_gram2700 box27686_30_gram2701
private theorem box27686_30_gram2699_checked : box27686_30_gram2699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2695_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2699_run box27686_30_gram2699_left_eq box27686_30_gram2699_right_eq box27686_30_gram2700_checked box27686_30_gram2701_checked

def box27686_30_gram2695 : Tree 12 := .split 2 0x43717031 1 10 (136536296550634) box27686_30_gram2696 box27686_30_gram2699
private theorem box27686_30_gram2695_checked : box27686_30_gram2695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2694_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2695_run box27686_30_gram2695_left_eq box27686_30_gram2695_right_eq box27686_30_gram2696_checked box27686_30_gram2699_checked

private def box27686_30_gram2702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2694_right.bind (run row27686Orientation.signs 19 0x762161752173762132a06175a273762132a0a273217332a0a273a073a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram2702_run0 : Option (Grid 12) := box27686_30_gram2702_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2702_run0_eq : (box27686_30_gram2694_right.bind (run row27686Orientation.signs 19 0x762161752173762132a06175a273762132a0a273217332a0a273a073a072a371537143717031)) = box27686_30_gram2702_run0 := by decide +kernel

private theorem box27686_30_gram2702_run : box27686_30_gram2694_right.bind (run row27686Orientation.signs 19 0x762161752173762132a06175a273762132a0a273217332a0a273a073a072a371537143717031) = box27686_30_gram2702_run0 :=
  box27686_30_gram2702_run0_eq

private def box27686_30_gram2702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2702_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2702_left : Option (Grid 12) := box27686_30_gram2702_leftRows.map Grid.ofRows
private theorem box27686_30_gram2702_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2702_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2702_left := by decide +kernel

private def box27686_30_gram2702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2702_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2702_right : Option (Grid 12) := box27686_30_gram2702_rightRows.map Grid.ofRows
private theorem box27686_30_gram2702_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2702_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2702_right := by decide +kernel

private def box27686_30_gram2703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2702_left.bind (run row27686Orientation.signs 32 0xa153a3825362826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b6617582a3a273527381732173a07387a1967170518621762132a0984086b996b884a798b6617582a3a27381732173a0738073507387a182a19671a0517051973150318621762132a0984082a3a273827381732173a073807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2703_run0 : Option (Grid 12) := box27686_30_gram2703_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2703_run0_eq : (box27686_30_gram2702_left.bind (run row27686Orientation.signs 32 0xa153a3825362826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b6617582a3a273527381732173a07387a1967170518621762132a0984086b996b884a798b6617582a3a27381732173a0738073507387a182a19671a0517051973150318621762132a0984082a3a273827381732173a073807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371)) = box27686_30_gram2703_run0 := by decide +kernel

private def box27686_30_gram2703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2703_run0.bind (run row27686Orientation.signs 32 0xa153a3825362826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b6617582a3a273527381732173a07387a1967170518621762132a0984086b996b884a798b6617582a3a27381732173a0738073507387a182a19671a0517051))).map Grid.toRows)
private def box27686_30_gram2703_run32 : Option (Grid 12) := box27686_30_gram2703_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2703_run32_eq : (box27686_30_gram2703_run0.bind (run row27686Orientation.signs 32 0xa153a3825362826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b6617582a3a273527381732173a07387a1967170518621762132a0984086b996b884a798b6617582a3a27381732173a0738073507387a182a19671a0517051)) = box27686_30_gram2703_run32 := by decide +kernel

private def box27686_30_gram2703_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2703_run32.bind (run row27686Orientation.signs 18 0xa153a3825362826186b963b996b8b39898b6617596718621762132a0984086b996b884a7))).map Grid.toRows)
private def box27686_30_gram2703_run64 : Option (Grid 12) := box27686_30_gram2703_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2703_run64_eq : (box27686_30_gram2703_run32.bind (run row27686Orientation.signs 18 0xa153a3825362826186b963b996b8b39898b6617596718621762132a0984086b996b884a7)) = box27686_30_gram2703_run64 := by decide +kernel

private theorem box27686_30_gram2703_run : box27686_30_gram2702_left.bind (run row27686Orientation.signs 82 0xa153a3825362826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b6617582a3a273527381732173a07387a1967170518621762132a0984086b996b884a798b6617582a3a27381732173a0738073507387a182a19671a0517051973150318621762132a0984082a3a273827381732173a073807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371) = box27686_30_gram2703_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0xa153a3825362826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b6617582a3a273527381732173a07387a1967170518621762132a0984086b996b884a798b6617582a3a27381732173a0738073507387a182a19671a0517051973150318621762132a0984082a3a273827381732173a073807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371 box27686_30_gram2703_run0_eq (run_from_eq row27686Orientation.signs 32 18 0xa153a3825362826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b6617582a3a273527381732173a07387a1967170518621762132a0984086b996b884a798b6617582a3a27381732173a0738073507387a182a19671a0517051 box27686_30_gram2703_run32_eq (box27686_30_gram2703_run64_eq))

def box27686_30_gram2703 : Tree 12 := .close 82 0xa153a3825362826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b6617582a3a273527381732173a07387a1967170518621762132a0984086b996b884a798b6617582a3a27381732173a0738073507387a182a19671a0517051973150318621762132a0984082a3a273827381732173a073807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371
private theorem box27686_30_gram2703_checked : box27686_30_gram2703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2702_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2703_run (by decide +kernel)

private def box27686_30_gram2704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2702_right.bind (run row27686Orientation.signs 28 0x61a5705132a0a940a27381732173507387a1a051705132a0a273a0735073537170514031a62132a043a787a3a273a073507375a1a471a371))).map Grid.toRows)
private def box27686_30_gram2704_run0 : Option (Grid 12) := box27686_30_gram2704_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2704_run0_eq : (box27686_30_gram2702_right.bind (run row27686Orientation.signs 28 0x61a5705132a0a940a27381732173507387a1a051705132a0a273a0735073537170514031a62132a043a787a3a273a073507375a1a471a371)) = box27686_30_gram2704_run0 := by decide +kernel

private theorem box27686_30_gram2704_run : box27686_30_gram2702_right.bind (run row27686Orientation.signs 28 0x61a5705132a0a940a27381732173507387a1a051705132a0a273a0735073537170514031a62132a043a787a3a273a073507375a1a471a371) = box27686_30_gram2704_run0 :=
  box27686_30_gram2704_run0_eq

private def box27686_30_gram2704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2704_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2704_left : Option (Grid 12) := box27686_30_gram2704_leftRows.map Grid.ofRows
private theorem box27686_30_gram2704_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2704_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2704_left := by decide +kernel

private def box27686_30_gram2704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2704_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2704_right : Option (Grid 12) := box27686_30_gram2704_rightRows.map Grid.ofRows
private theorem box27686_30_gram2704_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2704_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2704_right := by decide +kernel

private def box27686_30_gram2705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2704_left.bind (run row27686Orientation.signs 19 0x96b898b698739671867197317621984084a7617587a380a3217391439043a471a37143717621))).map Grid.toRows)
private def box27686_30_gram2705_run0 : Option (Grid 12) := box27686_30_gram2705_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2705_run0_eq : (box27686_30_gram2704_left.bind (run row27686Orientation.signs 19 0x96b898b698739671867197317621984084a7617587a380a3217391439043a471a37143717621)) = box27686_30_gram2705_run0 := by decide +kernel

private theorem box27686_30_gram2705_run : box27686_30_gram2704_left.bind (run row27686Orientation.signs 19 0x96b898b698739671867197317621984084a7617587a380a3217391439043a471a37143717621) = box27686_30_gram2705_run0 :=
  box27686_30_gram2705_run0_eq

def box27686_30_gram2705 : Tree 12 := .close 19 0x96b898b698739671867197317621984084a7617587a380a3217391439043a471a37143717621
private theorem box27686_30_gram2705_checked : box27686_30_gram2705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2704_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2705_run (by decide +kernel)

private def box27686_30_gram2706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2704_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6617582a3a27382738173217387a182a1967186719731762132a0984084a7617587a390a380a3a27381732173a07380739143a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_30_gram2706_run0 : Option (Grid 12) := box27686_30_gram2706_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2706_run0_eq : (box27686_30_gram2704_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6617582a3a27382738173217387a182a1967186719731762132a0984084a7617587a390a380a3a27381732173a07380739143a07287a175a1a471a371437170317621)) = box27686_30_gram2706_run0 := by decide +kernel

private def box27686_30_gram2706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2706_run0.bind (run row27686Orientation.signs 5 0x862186b996b898b66175))).map Grid.toRows)
private def box27686_30_gram2706_run32 : Option (Grid 12) := box27686_30_gram2706_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2706_run32_eq : (box27686_30_gram2706_run0.bind (run row27686Orientation.signs 5 0x862186b996b898b66175)) = box27686_30_gram2706_run32 := by decide +kernel

private theorem box27686_30_gram2706_run : box27686_30_gram2704_right.bind (run row27686Orientation.signs 37 0x862186b996b898b6617582a3a27382738173217387a182a1967186719731762132a0984084a7617587a390a380a3a27381732173a07380739143a07287a175a1a471a371437170317621) = box27686_30_gram2706_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x862186b996b898b6617582a3a27382738173217387a182a1967186719731762132a0984084a7617587a390a380a3a27381732173a07380739143a07287a175a1a471a371437170317621 box27686_30_gram2706_run0_eq (box27686_30_gram2706_run32_eq)

def box27686_30_gram2706 : Tree 12 := .close 37 0x862186b996b898b6617582a3a27382738173217387a182a1967186719731762132a0984084a7617587a390a380a3a27381732173a07380739143a07287a175a1a471a371437170317621
private theorem box27686_30_gram2706_checked : box27686_30_gram2706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2704_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2706_run (by decide +kernel)

def box27686_30_gram2704 : Tree 12 := .split 28 0x61a5705132a0a940a27381732173507387a1a051705132a0a273a0735073537170514031a62132a043a787a3a273a073507375a1a471a371 1 7 (-46305293228487) box27686_30_gram2705 box27686_30_gram2706
private theorem box27686_30_gram2704_checked : box27686_30_gram2704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2702_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2704_run box27686_30_gram2704_left_eq box27686_30_gram2704_right_eq box27686_30_gram2705_checked box27686_30_gram2706_checked

def box27686_30_gram2702 : Tree 12 := .split 19 0x762161752173762132a06175a273762132a0a273217332a0a273a073a072a371537143717031 1 10 (136536296550634) box27686_30_gram2703 box27686_30_gram2704
private theorem box27686_30_gram2702_checked : box27686_30_gram2702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2694_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2702_run box27686_30_gram2702_left_eq box27686_30_gram2702_right_eq box27686_30_gram2703_checked box27686_30_gram2704_checked

def box27686_30_gram2694 : Tree 12 := .split 7 0x61a5a65376536352527375a15371 3 7 (51137553204794) box27686_30_gram2695 box27686_30_gram2702
theorem box27686_30_gram2694_checked : box27686_30_gram2694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2693_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2694_run box27686_30_gram2694_left_eq box27686_30_gram2694_right_eq box27686_30_gram2695_checked box27686_30_gram2702_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
