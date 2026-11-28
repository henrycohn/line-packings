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
private def box27686_31_gram2884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2883_left.bind (run row27686Orientation.signs 7 0x61a5a65376536352527375a15371))).map Grid.toRows)
private def box27686_31_gram2884_run0 : Option (Grid 12) := box27686_31_gram2884_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2884_run0_eq : (box27686_31_gram2883_left.bind (run row27686Orientation.signs 7 0x61a5a65376536352527375a15371)) = box27686_31_gram2884_run0 := by decide +kernel

private theorem box27686_31_gram2884_run : box27686_31_gram2883_left.bind (run row27686Orientation.signs 7 0x61a5a65376536352527375a15371) = box27686_31_gram2884_run0 :=
  box27686_31_gram2884_run0_eq

private def box27686_31_gram2884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2884_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2884_left : Option (Grid 12) := box27686_31_gram2884_leftRows.map Grid.ofRows
private theorem box27686_31_gram2884_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2884_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2884_left := by decide +kernel

private def box27686_31_gram2884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2884_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2884_right : Option (Grid 12) := box27686_31_gram2884_rightRows.map Grid.ofRows
private theorem box27686_31_gram2884_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2884_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2884_right := by decide +kernel

private theorem box27686_31_gram2885_run : box27686_31_gram2884_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2884_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2884_left

private def box27686_31_gram2885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2884_left 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2885_left : Option (Grid 12) := box27686_31_gram2885_leftRows.map Grid.ofRows
private theorem box27686_31_gram2885_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2884_left 0 0 1 10 (136869301531349) false = box27686_31_gram2885_left := by decide +kernel

private def box27686_31_gram2885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2884_left 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2885_right : Option (Grid 12) := box27686_31_gram2885_rightRows.map Grid.ofRows
private theorem box27686_31_gram2885_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2884_left 0 0 1 10 (136869301531349) true = box27686_31_gram2885_right := by decide +kernel

private def box27686_31_gram2886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2885_left.bind (run row27686Orientation.signs 25 0x8173217387a182a132a0a27382738173217332a0a273a073a0517051503153714031321043a787a32173507375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2886_run0 : Option (Grid 12) := box27686_31_gram2886_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2886_run0_eq : (box27686_31_gram2885_left.bind (run row27686Orientation.signs 25 0x8173217387a182a132a0a27382738173217332a0a273a073a0517051503153714031321043a787a32173507375a1a471a371)) = box27686_31_gram2886_run0 := by decide +kernel

private theorem box27686_31_gram2886_run : box27686_31_gram2885_left.bind (run row27686Orientation.signs 25 0x8173217387a182a132a0a27382738173217332a0a273a073a0517051503153714031321043a787a32173507375a1a471a371) = box27686_31_gram2886_run0 :=
  box27686_31_gram2886_run0_eq

private def box27686_31_gram2886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2886_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2886_left : Option (Grid 12) := box27686_31_gram2886_leftRows.map Grid.ofRows
private theorem box27686_31_gram2886_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2886_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2886_left := by decide +kernel

private def box27686_31_gram2886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2886_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2886_right : Option (Grid 12) := box27686_31_gram2886_rightRows.map Grid.ofRows
private theorem box27686_31_gram2886_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2886_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2886_right := by decide +kernel

private def box27686_31_gram2887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2886_left.bind (run row27686Orientation.signs 20 0x96b898b698739671973186217621984084a7617587a382a380a32173914375a1a471a37143717621))).map Grid.toRows)
private def box27686_31_gram2887_run0 : Option (Grid 12) := box27686_31_gram2887_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2887_run0_eq : (box27686_31_gram2886_left.bind (run row27686Orientation.signs 20 0x96b898b698739671973186217621984084a7617587a382a380a32173914375a1a471a37143717621)) = box27686_31_gram2887_run0 := by decide +kernel

private theorem box27686_31_gram2887_run : box27686_31_gram2886_left.bind (run row27686Orientation.signs 20 0x96b898b698739671973186217621984084a7617587a382a380a32173914375a1a471a37143717621) = box27686_31_gram2887_run0 :=
  box27686_31_gram2887_run0_eq

def box27686_31_gram2887 : Tree 12 := .close 20 0x96b898b698739671973186217621984084a7617587a382a380a32173914375a1a471a37143717621
private theorem box27686_31_gram2887_checked : box27686_31_gram2887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2886_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2887_run (by decide +kernel)

private def box27686_31_gram2888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2886_right.bind (run row27686Orientation.signs 28 0x86b996b898b69671973186217621984084a7617587a382a380a3a27381732173a073807391439043a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2888_run0 : Option (Grid 12) := box27686_31_gram2888_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2888_run0_eq : (box27686_31_gram2886_right.bind (run row27686Orientation.signs 28 0x86b996b898b69671973186217621984084a7617587a382a380a3a27381732173a073807391439043a07287a175a1a471a371437170317621)) = box27686_31_gram2888_run0 := by decide +kernel

private theorem box27686_31_gram2888_run : box27686_31_gram2886_right.bind (run row27686Orientation.signs 28 0x86b996b898b69671973186217621984084a7617587a382a380a3a27381732173a073807391439043a07287a175a1a471a371437170317621) = box27686_31_gram2888_run0 :=
  box27686_31_gram2888_run0_eq

def box27686_31_gram2888 : Tree 12 := .close 28 0x86b996b898b69671973186217621984084a7617587a382a380a3a27381732173a073807391439043a07287a175a1a471a371437170317621
private theorem box27686_31_gram2888_checked : box27686_31_gram2888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2886_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2888_run (by decide +kernel)

def box27686_31_gram2886 : Tree 12 := .split 25 0x8173217387a182a132a0a27382738173217332a0a273a073a0517051503153714031321043a787a32173507375a1a471a371 1 7 (-46737551794285) box27686_31_gram2887 box27686_31_gram2888
private theorem box27686_31_gram2886_checked : box27686_31_gram2886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2885_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2886_run box27686_31_gram2886_left_eq box27686_31_gram2886_right_eq box27686_31_gram2887_checked box27686_31_gram2888_checked

private def box27686_31_gram2889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2885_right.bind (run row27686Orientation.signs 29 0x61a5a62132a0a94061a5a27382732173a05132a0a2735073a051705132a0507387a1a051705150315371403143a787a3a273507375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2889_run0 : Option (Grid 12) := box27686_31_gram2889_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2889_run0_eq : (box27686_31_gram2885_right.bind (run row27686Orientation.signs 29 0x61a5a62132a0a94061a5a27382732173a05132a0a2735073a051705132a0507387a1a051705150315371403143a787a3a273507375a1a471a371)) = box27686_31_gram2889_run0 := by decide +kernel

private theorem box27686_31_gram2889_run : box27686_31_gram2885_right.bind (run row27686Orientation.signs 29 0x61a5a62132a0a94061a5a27382732173a05132a0a2735073a051705132a0507387a1a051705150315371403143a787a3a273507375a1a471a371) = box27686_31_gram2889_run0 :=
  box27686_31_gram2889_run0_eq

private def box27686_31_gram2889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2889_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2889_left : Option (Grid 12) := box27686_31_gram2889_leftRows.map Grid.ofRows
private theorem box27686_31_gram2889_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2889_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2889_left := by decide +kernel

private def box27686_31_gram2889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2889_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2889_right : Option (Grid 12) := box27686_31_gram2889_rightRows.map Grid.ofRows
private theorem box27686_31_gram2889_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2889_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2889_right := by decide +kernel

private def box27686_31_gram2890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2889_left.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b6617582a38273967186719731762132a0984084a7617587a380a381732173a07380739143904375a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2890_run0 : Option (Grid 12) := box27686_31_gram2890_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2890_run0_eq : (box27686_31_gram2889_left.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b6617582a38273967186719731762132a0984084a7617587a380a381732173a07380739143904375a1a471a371437170317621)) = box27686_31_gram2890_run0 := by decide +kernel

private theorem box27686_31_gram2890_run : box27686_31_gram2889_left.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b6617582a38273967186719731762132a0984084a7617587a380a381732173a07380739143904375a1a471a371437170317621) = box27686_31_gram2890_run0 :=
  box27686_31_gram2890_run0_eq

def box27686_31_gram2890 : Tree 12 := .close 31 0x81628132826186b996b898b6617582a38273967186719731762132a0984084a7617587a380a381732173a07380739143904375a1a471a371437170317621
private theorem box27686_31_gram2890_checked : box27686_31_gram2890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2889_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2890_run (by decide +kernel)

private def box27686_31_gram2891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2889_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b376b375637598a2b792967163718621762192a0a94086b998b6b29661a56175b79490a3a273827381732173a0739853967195715371705197314031a6218621762192a032a0a940617587a390a38573a27381732173a07350739143a07287a175a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram2891_run0 : Option (Grid 12) := box27686_31_gram2891_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2891_run0_eq : (box27686_31_gram2889_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b376b375637598a2b792967163718621762192a0a94086b998b6b29661a56175b79490a3a273827381732173a0739853967195715371705197314031a6218621762192a032a0a940617587a390a38573a27381732173a07350739143a07287a175a1a471a3715371437170317621)) = box27686_31_gram2891_run0 := by decide +kernel

private def box27686_31_gram2891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2891_run0.bind (run row27686Orientation.signs 26 0x63b996b898b6b376b375637598a2b792967163718621762192a0a94086b998b6b29661a56175b79490a3a273827381732173a073))).map Grid.toRows)
private def box27686_31_gram2891_run32 : Option (Grid 12) := box27686_31_gram2891_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2891_run32_eq : (box27686_31_gram2891_run0.bind (run row27686Orientation.signs 26 0x63b996b898b6b376b375637598a2b792967163718621762192a0a94086b998b6b29661a56175b79490a3a273827381732173a073)) = box27686_31_gram2891_run32 := by decide +kernel

private theorem box27686_31_gram2891_run : box27686_31_gram2889_right.bind (run row27686Orientation.signs 58 0x63b996b898b6b376b375637598a2b792967163718621762192a0a94086b998b6b29661a56175b79490a3a273827381732173a0739853967195715371705197314031a6218621762192a032a0a940617587a390a38573a27381732173a07350739143a07287a175a1a471a3715371437170317621) = box27686_31_gram2891_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b898b6b376b375637598a2b792967163718621762192a0a94086b998b6b29661a56175b79490a3a273827381732173a0739853967195715371705197314031a6218621762192a032a0a940617587a390a38573a27381732173a07350739143a07287a175a1a471a3715371437170317621 box27686_31_gram2891_run0_eq (box27686_31_gram2891_run32_eq)

def box27686_31_gram2891 : Tree 12 := .close 58 0x63b996b898b6b376b375637598a2b792967163718621762192a0a94086b998b6b29661a56175b79490a3a273827381732173a0739853967195715371705197314031a6218621762192a032a0a940617587a390a38573a27381732173a07350739143a07287a175a1a471a3715371437170317621
private theorem box27686_31_gram2891_checked : box27686_31_gram2891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2889_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2891_run (by decide +kernel)

def box27686_31_gram2889 : Tree 12 := .split 29 0x61a5a62132a0a94061a5a27382732173a05132a0a2735073a051705132a0507387a1a051705150315371403143a787a3a273507375a1a471a371 1 7 (-46737551794285) box27686_31_gram2890 box27686_31_gram2891
private theorem box27686_31_gram2889_checked : box27686_31_gram2889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2885_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2889_run box27686_31_gram2889_left_eq box27686_31_gram2889_right_eq box27686_31_gram2890_checked box27686_31_gram2891_checked

def box27686_31_gram2885 : Tree 12 := .split 0 0x0 1 10 (136869301531349) box27686_31_gram2886 box27686_31_gram2889
private theorem box27686_31_gram2885_checked : box27686_31_gram2885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2884_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2885_run box27686_31_gram2885_left_eq box27686_31_gram2885_right_eq box27686_31_gram2886_checked box27686_31_gram2889_checked

private def box27686_31_gram2892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2884_right.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_31_gram2892_run0 : Option (Grid 12) := box27686_31_gram2892_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2892_run0_eq : (box27686_31_gram2884_right.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_31_gram2892_run0 := by decide +kernel

private theorem box27686_31_gram2892_run : box27686_31_gram2884_right.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_31_gram2892_run0 :=
  box27686_31_gram2892_run0_eq

private def box27686_31_gram2892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2892_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2892_left : Option (Grid 12) := box27686_31_gram2892_leftRows.map Grid.ofRows
private theorem box27686_31_gram2892_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2892_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2892_left := by decide +kernel

private def box27686_31_gram2892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2892_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2892_right : Option (Grid 12) := box27686_31_gram2892_rightRows.map Grid.ofRows
private theorem box27686_31_gram2892_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2892_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2892_right := by decide +kernel

private def box27686_31_gram2893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2892_left.bind (run row27686Orientation.signs 32 0x217332a0984084a7617582a38573a2738173807387a182a1a051762132a0617550317621a273827381732173507391435371403132a043a7957487a3a273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2893_run0 : Option (Grid 12) := box27686_31_gram2893_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2893_run0_eq : (box27686_31_gram2892_left.bind (run row27686Orientation.signs 32 0x217332a0984084a7617582a38573a2738173807387a182a1a051762132a0617550317621a273827381732173507391435371403132a043a7957487a3a273a07375a154a1a471a371)) = box27686_31_gram2893_run0 := by decide +kernel

private def box27686_31_gram2893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2893_run0.bind (run row27686Orientation.signs 4 0x217332a0984084a7))).map Grid.toRows)
private def box27686_31_gram2893_run32 : Option (Grid 12) := box27686_31_gram2893_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2893_run32_eq : (box27686_31_gram2893_run0.bind (run row27686Orientation.signs 4 0x217332a0984084a7)) = box27686_31_gram2893_run32 := by decide +kernel

private theorem box27686_31_gram2893_run : box27686_31_gram2892_left.bind (run row27686Orientation.signs 36 0x217332a0984084a7617582a38573a2738173807387a182a1a051762132a0617550317621a273827381732173507391435371403132a043a7957487a3a273a07375a154a1a471a371) = box27686_31_gram2893_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x217332a0984084a7617582a38573a2738173807387a182a1a051762132a0617550317621a273827381732173507391435371403132a043a7957487a3a273a07375a154a1a471a371 box27686_31_gram2893_run0_eq (box27686_31_gram2893_run32_eq)

private def box27686_31_gram2893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2893_run32 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2893_left : Option (Grid 12) := box27686_31_gram2893_leftRows.map Grid.ofRows
private theorem box27686_31_gram2893_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2893_run32 0 0 1 7 (-46737551794285) false = box27686_31_gram2893_left := by decide +kernel

private def box27686_31_gram2893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2893_run32 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2893_right : Option (Grid 12) := box27686_31_gram2893_rightRows.map Grid.ofRows
private theorem box27686_31_gram2893_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2893_run32 0 0 1 7 (-46737551794285) true = box27686_31_gram2893_right := by decide +kernel

private def box27686_31_gram2894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2893_left.bind (run row27686Orientation.signs 32 0x409898b680739843904396718471705197315031403186217621984086b984a798b69675617587a382a380a3a27381732173985397539543914375a1967195715471a37153714371973186217621))).map Grid.toRows)
private def box27686_31_gram2894_run0 : Option (Grid 12) := box27686_31_gram2894_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2894_run0_eq : (box27686_31_gram2893_left.bind (run row27686Orientation.signs 32 0x409898b680739843904396718471705197315031403186217621984086b984a798b69675617587a382a380a3a27381732173985397539543914375a1967195715471a37153714371973186217621)) = box27686_31_gram2894_run0 := by decide +kernel

private def box27686_31_gram2894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2894_run0.bind (run row27686Orientation.signs 7 0x409898b680739843904396718471))).map Grid.toRows)
private def box27686_31_gram2894_run32 : Option (Grid 12) := box27686_31_gram2894_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2894_run32_eq : (box27686_31_gram2894_run0.bind (run row27686Orientation.signs 7 0x409898b680739843904396718471)) = box27686_31_gram2894_run32 := by decide +kernel

private theorem box27686_31_gram2894_run : box27686_31_gram2893_left.bind (run row27686Orientation.signs 39 0x409898b680739843904396718471705197315031403186217621984086b984a798b69675617587a382a380a3a27381732173985397539543914375a1967195715471a37153714371973186217621) = box27686_31_gram2894_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x409898b680739843904396718471705197315031403186217621984086b984a798b69675617587a382a380a3a27381732173985397539543914375a1967195715471a37153714371973186217621 box27686_31_gram2894_run0_eq (box27686_31_gram2894_run32_eq)

def box27686_31_gram2894 : Tree 12 := .close 39 0x409898b680739843904396718471705197315031403186217621984086b984a798b69675617587a382a380a3a27381732173985397539543914375a1967195715471a37153714371973186217621
private theorem box27686_31_gram2894_checked : box27686_31_gram2894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2893_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2894_run (by decide +kernel)

private def box27686_31_gram2895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2893_right.bind (run row27686Orientation.signs 32 0x96b898b6984396718471973186217621984086b984a798b69675617587a382a380a3a27381732173a07397539543914387a175a196719571a4715471a37153714371973186217621))).map Grid.toRows)
private def box27686_31_gram2895_run0 : Option (Grid 12) := box27686_31_gram2895_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2895_run0_eq : (box27686_31_gram2893_right.bind (run row27686Orientation.signs 32 0x96b898b6984396718471973186217621984086b984a798b69675617587a382a380a3a27381732173a07397539543914387a175a196719571a4715471a37153714371973186217621)) = box27686_31_gram2895_run0 := by decide +kernel

private def box27686_31_gram2895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2895_run0.bind (run row27686Orientation.signs 4 0x96b898b698439671))).map Grid.toRows)
private def box27686_31_gram2895_run32 : Option (Grid 12) := box27686_31_gram2895_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2895_run32_eq : (box27686_31_gram2895_run0.bind (run row27686Orientation.signs 4 0x96b898b698439671)) = box27686_31_gram2895_run32 := by decide +kernel

private theorem box27686_31_gram2895_run : box27686_31_gram2893_right.bind (run row27686Orientation.signs 36 0x96b898b6984396718471973186217621984086b984a798b69675617587a382a380a3a27381732173a07397539543914387a175a196719571a4715471a37153714371973186217621) = box27686_31_gram2895_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b898b6984396718471973186217621984086b984a798b69675617587a382a380a3a27381732173a07397539543914387a175a196719571a4715471a37153714371973186217621 box27686_31_gram2895_run0_eq (box27686_31_gram2895_run32_eq)

def box27686_31_gram2895 : Tree 12 := .close 36 0x96b898b6984396718471973186217621984086b984a798b69675617587a382a380a3a27381732173a07397539543914387a175a196719571a4715471a37153714371973186217621
private theorem box27686_31_gram2895_checked : box27686_31_gram2895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2893_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2895_run (by decide +kernel)

def box27686_31_gram2893 : Tree 12 := .split 36 0x217332a0984084a7617582a38573a2738173807387a182a1a051762132a0617550317621a273827381732173507391435371403132a043a7957487a3a273a07375a154a1a471a371 1 7 (-46737551794285) box27686_31_gram2894 box27686_31_gram2895
private theorem box27686_31_gram2893_checked : box27686_31_gram2893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2892_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2893_run box27686_31_gram2893_left_eq box27686_31_gram2893_right_eq box27686_31_gram2894_checked box27686_31_gram2895_checked

private def box27686_31_gram2896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2892_right.bind (run row27686Orientation.signs 17 0x32a06175a273217387a1762132a0a2732173403132a043a7a273a07375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2896_run0 : Option (Grid 12) := box27686_31_gram2896_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2896_run0_eq : (box27686_31_gram2892_right.bind (run row27686Orientation.signs 17 0x32a06175a273217387a1762132a0a2732173403132a043a7a273a07375a1a471a371)) = box27686_31_gram2896_run0 := by decide +kernel

private theorem box27686_31_gram2896_run : box27686_31_gram2892_right.bind (run row27686Orientation.signs 17 0x32a06175a273217387a1762132a0a2732173403132a043a7a273a07375a1a471a371) = box27686_31_gram2896_run0 :=
  box27686_31_gram2896_run0_eq

private def box27686_31_gram2896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2896_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2896_left : Option (Grid 12) := box27686_31_gram2896_leftRows.map Grid.ofRows
private theorem box27686_31_gram2896_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2896_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2896_left := by decide +kernel

private def box27686_31_gram2896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2896_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2896_right : Option (Grid 12) := box27686_31_gram2896_rightRows.map Grid.ofRows
private theorem box27686_31_gram2896_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2896_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2896_right := by decide +kernel

private def box27686_31_gram2897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2896_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b66375987396718671537197317621984084a781a7617587a380a32173a07380739143904375a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2897_run0 : Option (Grid 12) := box27686_31_gram2897_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2897_run0_eq : (box27686_31_gram2896_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b66375987396718671537197317621984084a781a7617587a380a32173a07380739143904375a1a471a371437170317621)) = box27686_31_gram2897_run0 := by decide +kernel

private theorem box27686_31_gram2897_run : box27686_31_gram2896_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b66375987396718671537197317621984084a781a7617587a380a32173a07380739143904375a1a471a371437170317621) = box27686_31_gram2897_run0 :=
  box27686_31_gram2897_run0_eq

def box27686_31_gram2897 : Tree 12 := .close 28 0x63b996b8b39898b66375987396718671537197317621984084a781a7617587a380a32173a07380739143904375a1a471a371437170317621
private theorem box27686_31_gram2897_checked : box27686_31_gram2897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2896_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2897_run (by decide +kernel)

private def box27686_31_gram2898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2896_right.bind (run row27686Orientation.signs 32 0xb19898b681b6b186b17661a56175b19398a2b792b16296718261a62186217621a94086b998b6b2966175b794b38482a390a3a27382738173217382a19671867197314031762192a032a0a940984084a7617587a380a32173a073807391439043a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2898_run0 : Option (Grid 12) := box27686_31_gram2898_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2898_run0_eq : (box27686_31_gram2896_right.bind (run row27686Orientation.signs 32 0xb19898b681b6b186b17661a56175b19398a2b792b16296718261a62186217621a94086b998b6b2966175b794b38482a390a3a27382738173217382a19671867197314031762192a032a0a940984084a7617587a380a32173a073807391439043a07287a175a1a471a371437170317621)) = box27686_31_gram2898_run0 := by decide +kernel

private def box27686_31_gram2898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2898_run0.bind (run row27686Orientation.signs 24 0xb19898b681b6b186b17661a56175b19398a2b792b16296718261a62186217621a94086b998b6b2966175b794b38482a3))).map Grid.toRows)
private def box27686_31_gram2898_run32 : Option (Grid 12) := box27686_31_gram2898_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2898_run32_eq : (box27686_31_gram2898_run0.bind (run row27686Orientation.signs 24 0xb19898b681b6b186b17661a56175b19398a2b792b16296718261a62186217621a94086b998b6b2966175b794b38482a3)) = box27686_31_gram2898_run32 := by decide +kernel

private theorem box27686_31_gram2898_run : box27686_31_gram2896_right.bind (run row27686Orientation.signs 56 0xb19898b681b6b186b17661a56175b19398a2b792b16296718261a62186217621a94086b998b6b2966175b794b38482a390a3a27382738173217382a19671867197314031762192a032a0a940984084a7617587a380a32173a073807391439043a07287a175a1a471a371437170317621) = box27686_31_gram2898_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb19898b681b6b186b17661a56175b19398a2b792b16296718261a62186217621a94086b998b6b2966175b794b38482a390a3a27382738173217382a19671867197314031762192a032a0a940984084a7617587a380a32173a073807391439043a07287a175a1a471a371437170317621 box27686_31_gram2898_run0_eq (box27686_31_gram2898_run32_eq)

def box27686_31_gram2898 : Tree 12 := .close 56 0xb19898b681b6b186b17661a56175b19398a2b792b16296718261a62186217621a94086b998b6b2966175b794b38482a390a3a27382738173217382a19671867197314031762192a032a0a940984084a7617587a380a32173a073807391439043a07287a175a1a471a371437170317621
private theorem box27686_31_gram2898_checked : box27686_31_gram2898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2896_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2898_run (by decide +kernel)

def box27686_31_gram2896 : Tree 12 := .split 17 0x32a06175a273217387a1762132a0a2732173403132a043a7a273a07375a1a471a371 1 7 (-46737551794285) box27686_31_gram2897 box27686_31_gram2898
private theorem box27686_31_gram2896_checked : box27686_31_gram2896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2892_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2896_run box27686_31_gram2896_left_eq box27686_31_gram2896_right_eq box27686_31_gram2897_checked box27686_31_gram2898_checked

def box27686_31_gram2892 : Tree 12 := .split 2 0xa0727031 1 10 (136869301531349) box27686_31_gram2893 box27686_31_gram2896
private theorem box27686_31_gram2892_checked : box27686_31_gram2892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2884_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2892_run box27686_31_gram2892_left_eq box27686_31_gram2892_right_eq box27686_31_gram2893_checked box27686_31_gram2896_checked

def box27686_31_gram2884 : Tree 12 := .split 7 0x61a5a65376536352527375a15371 3 7 (51527598439919) box27686_31_gram2885 box27686_31_gram2892
theorem box27686_31_gram2884_checked : box27686_31_gram2884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2883_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2884_run box27686_31_gram2884_left_eq box27686_31_gram2884_right_eq box27686_31_gram2885_checked box27686_31_gram2892_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
