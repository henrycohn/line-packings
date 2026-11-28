module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1756_right.bind (run row27686Orientation.signs 5 0x40319230914343713270))).map Grid.toRows)
private def box27686_26_gram1770_run0 : Option (Grid 12) := box27686_26_gram1770_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1770_run0_eq : (box27686_26_gram1756_right.bind (run row27686Orientation.signs 5 0x40319230914343713270)) = box27686_26_gram1770_run0 := by decide +kernel

private theorem box27686_26_gram1770_run : box27686_26_gram1756_right.bind (run row27686Orientation.signs 5 0x40319230914343713270) = box27686_26_gram1770_run0 :=
  box27686_26_gram1770_run0_eq

private def box27686_26_gram1770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1770_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram1770_left : Option (Grid 12) := box27686_26_gram1770_leftRows.map Grid.ofRows
private theorem box27686_26_gram1770_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1770_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1770_left := by decide +kernel

private def box27686_26_gram1770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1770_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram1770_right : Option (Grid 12) := box27686_26_gram1770_rightRows.map Grid.ofRows
private theorem box27686_26_gram1770_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1770_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1770_right := by decide +kernel

private def box27686_26_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1770_left.bind (run row27686Orientation.signs 3 0xa34175a1a471))).map Grid.toRows)
private def box27686_26_gram1771_run0 : Option (Grid 12) := box27686_26_gram1771_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1771_run0_eq : (box27686_26_gram1770_left.bind (run row27686Orientation.signs 3 0xa34175a1a471)) = box27686_26_gram1771_run0 := by decide +kernel

private theorem box27686_26_gram1771_run : box27686_26_gram1770_left.bind (run row27686Orientation.signs 3 0xa34175a1a471) = box27686_26_gram1771_run0 :=
  box27686_26_gram1771_run0_eq

private def box27686_26_gram1771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1771_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1771_left : Option (Grid 12) := box27686_26_gram1771_leftRows.map Grid.ofRows
private theorem box27686_26_gram1771_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1771_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1771_left := by decide +kernel

private def box27686_26_gram1771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1771_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1771_right : Option (Grid 12) := box27686_26_gram1771_rightRows.map Grid.ofRows
private theorem box27686_26_gram1771_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1771_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1771_right := by decide +kernel

private def box27686_26_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1771_left.bind (run row27686Orientation.signs 32 0xa980a94090a480a4a094a0848073a091809184719031914091a4917497a387a38493a98398739871a3414031a940974087a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_26_gram1772_run0 : Option (Grid 12) := box27686_26_gram1772_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1772_run0_eq : (box27686_26_gram1771_left.bind (run row27686Orientation.signs 32 0xa980a94090a480a4a094a0848073a091809184719031914091a4917497a387a38493a98398739871a3414031a940974087a3a0739143a471a371437197317031)) = box27686_26_gram1772_run0 := by decide +kernel

private theorem box27686_26_gram1772_run : box27686_26_gram1771_left.bind (run row27686Orientation.signs 32 0xa980a94090a480a4a094a0848073a091809184719031914091a4917497a387a38493a98398739871a3414031a940974087a3a0739143a471a371437197317031) = box27686_26_gram1772_run0 :=
  box27686_26_gram1772_run0_eq

def box27686_26_gram1772 : Tree 12 := .close 32 0xa980a94090a480a4a094a0848073a091809184719031914091a4917497a387a38493a98398739871a3414031a940974087a3a0739143a471a371437197317031
private theorem box27686_26_gram1772_checked : box27686_26_gram1772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1771_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1772_run (by decide +kernel)

private def box27686_26_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1771_right.bind (run row27686Orientation.signs 27 0x819398a3a9839873a94097409140981087a3a07380737051a3415041973150314031a67587a3914375a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_26_gram1773_run0 : Option (Grid 12) := box27686_26_gram1773_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1773_run0_eq : (box27686_26_gram1771_right.bind (run row27686Orientation.signs 27 0x819398a3a9839873a94097409140981087a3a07380737051a3415041973150314031a67587a3914375a1a4715471a371537143717031)) = box27686_26_gram1773_run0 := by decide +kernel

private theorem box27686_26_gram1773_run : box27686_26_gram1771_right.bind (run row27686Orientation.signs 27 0x819398a3a9839873a94097409140981087a3a07380737051a3415041973150314031a67587a3914375a1a4715471a371537143717031) = box27686_26_gram1773_run0 :=
  box27686_26_gram1773_run0_eq

private def box27686_26_gram1773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1773_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1773_left : Option (Grid 12) := box27686_26_gram1773_leftRows.map Grid.ofRows
private theorem box27686_26_gram1773_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1773_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1773_left := by decide +kernel

private def box27686_26_gram1773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1773_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1773_right : Option (Grid 12) := box27686_26_gram1773_rightRows.map Grid.ofRows
private theorem box27686_26_gram1773_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1773_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1773_right := by decide +kernel

private def box27686_26_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1773_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a598a3957396719571a6218621a9409740914061a59174a9839783a273827381732173a073a653769263528741a341403192a0327087a392a390a384938193a9839783a2735273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram1774_run0 : Option (Grid 12) := box27686_26_gram1774_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1774_run0_eq : (box27686_26_gram1773_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a598a3957396719571a6218621a9409740914061a59174a9839783a273827381732173a073a653769263528741a341403192a0327087a392a390a384938193a9839783a2735273a07391436372a3715371437170313270)) = box27686_26_gram1774_run0 := by decide +kernel

private def box27686_26_gram1774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1774_run0.bind (run row27686Orientation.signs 16 0x826186b996b896a561a598a3957396719571a6218621a9409740914061a59174))).map Grid.toRows)
private def box27686_26_gram1774_run32 : Option (Grid 12) := box27686_26_gram1774_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1774_run32_eq : (box27686_26_gram1774_run0.bind (run row27686Orientation.signs 16 0x826186b996b896a561a598a3957396719571a6218621a9409740914061a59174)) = box27686_26_gram1774_run32 := by decide +kernel

private theorem box27686_26_gram1774_run : box27686_26_gram1773_left.bind (run row27686Orientation.signs 48 0x826186b996b896a561a598a3957396719571a6218621a9409740914061a59174a9839783a273827381732173a073a653769263528741a341403192a0327087a392a390a384938193a9839783a2735273a07391436372a3715371437170313270) = box27686_26_gram1774_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x826186b996b896a561a598a3957396719571a6218621a9409740914061a59174a9839783a273827381732173a073a653769263528741a341403192a0327087a392a390a384938193a9839783a2735273a07391436372a3715371437170313270 box27686_26_gram1774_run0_eq (box27686_26_gram1774_run32_eq)

def box27686_26_gram1774 : Tree 12 := .close 48 0x826186b996b896a561a598a3957396719571a6218621a9409740914061a59174a9839783a273827381732173a073a653769263528741a341403192a0327087a392a390a384938193a9839783a2735273a07391436372a3715371437170313270
private theorem box27686_26_gram1774_checked : box27686_26_gram1774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1773_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1774_run (by decide +kernel)

private def box27686_26_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1773_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a5917498a396a390a381939783a273827391732173a6536352874140313270a940917498a387a390a38493a98397835273a073637287a1a37163715371437170313270))).map Grid.toRows)
private def box27686_26_gram1775_run0 : Option (Grid 12) := box27686_26_gram1775_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1775_run0_eq : (box27686_26_gram1773_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a5917498a396a390a381939783a273827391732173a6536352874140313270a940917498a387a390a38493a98397835273a073637287a1a37163715371437170313270)) = box27686_26_gram1775_run0 := by decide +kernel

private def box27686_26_gram1775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1775_run0.bind (run row27686Orientation.signs 19 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a59174))).map Grid.toRows)
private def box27686_26_gram1775_run32 : Option (Grid 12) := box27686_26_gram1775_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1775_run32_eq : (box27686_26_gram1775_run0.bind (run row27686Orientation.signs 19 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a59174)) = box27686_26_gram1775_run32 := by decide +kernel

private theorem box27686_26_gram1775_run : box27686_26_gram1773_right.bind (run row27686Orientation.signs 51 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a5917498a396a390a381939783a273827391732173a6536352874140313270a940917498a387a390a38493a98397835273a073637287a1a37163715371437170313270) = box27686_26_gram1775_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a5917498a396a390a381939783a273827391732173a6536352874140313270a940917498a387a390a38493a98397835273a073637287a1a37163715371437170313270 box27686_26_gram1775_run0_eq (box27686_26_gram1775_run32_eq)

def box27686_26_gram1775 : Tree 12 := .close 51 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a5917498a396a390a381939783a273827391732173a6536352874140313270a940917498a387a390a38493a98397835273a073637287a1a37163715371437170313270
private theorem box27686_26_gram1775_checked : box27686_26_gram1775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1773_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1775_run (by decide +kernel)

def box27686_26_gram1773 : Tree 12 := .split 27 0x819398a3a9839873a94097409140981087a3a07380737051a3415041973150314031a67587a3914375a1a4715471a371537143717031 3 7 (37794724737578) box27686_26_gram1774 box27686_26_gram1775
private theorem box27686_26_gram1773_checked : box27686_26_gram1773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1771_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1773_run box27686_26_gram1773_left_eq box27686_26_gram1773_right_eq box27686_26_gram1774_checked box27686_26_gram1775_checked

def box27686_26_gram1771 : Tree 12 := .split 3 0xa34175a1a471 1 7 (-84002507784966) box27686_26_gram1772 box27686_26_gram1773
private theorem box27686_26_gram1771_checked : box27686_26_gram1771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1770_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1771_run box27686_26_gram1771_left_eq box27686_26_gram1771_right_eq box27686_26_gram1772_checked box27686_26_gram1773_checked

private theorem box27686_26_gram1776_run : box27686_26_gram1770_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1770_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1770_right

private def box27686_26_gram1776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1770_right 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1776_left : Option (Grid 12) := box27686_26_gram1776_leftRows.map Grid.ofRows
private theorem box27686_26_gram1776_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1770_right 0 0 1 7 (-84002507784966) false = box27686_26_gram1776_left := by decide +kernel

private def box27686_26_gram1776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1770_right 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1776_right : Option (Grid 12) := box27686_26_gram1776_rightRows.map Grid.ofRows
private theorem box27686_26_gram1776_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1770_right 0 0 1 7 (-84002507784966) true = box27686_26_gram1776_right := by decide +kernel

private def box27686_26_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1776_left.bind (run row27686Orientation.signs 24 0x90a39140b39898a3a983978398738471a9409840974084a787a380a3a073a051a3414031507375a1a471437197317031))).map Grid.toRows)
private def box27686_26_gram1777_run0 : Option (Grid 12) := box27686_26_gram1777_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1777_run0_eq : (box27686_26_gram1776_left.bind (run row27686Orientation.signs 24 0x90a39140b39898a3a983978398738471a9409840974084a787a380a3a073a051a3414031507375a1a471437197317031)) = box27686_26_gram1777_run0 := by decide +kernel

private theorem box27686_26_gram1777_run : box27686_26_gram1776_left.bind (run row27686Orientation.signs 24 0x90a39140b39898a3a983978398738471a9409840974084a787a380a3a073a051a3414031507375a1a471437197317031) = box27686_26_gram1777_run0 :=
  box27686_26_gram1777_run0_eq

private def box27686_26_gram1777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1777_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1777_left : Option (Grid 12) := box27686_26_gram1777_leftRows.map Grid.ofRows
private theorem box27686_26_gram1777_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1777_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1777_left := by decide +kernel

private def box27686_26_gram1777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1777_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1777_right : Option (Grid 12) := box27686_26_gram1777_rightRows.map Grid.ofRows
private theorem box27686_26_gram1777_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1777_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1777_right := by decide +kernel

private def box27686_26_gram1778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1777_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b781b7a8b2a8b398b198b26591748793819397839873b573a27382735273ba81b7818741327097409140b19887a3b7938493b193819390739143537143717031))).map Grid.toRows)
private def box27686_26_gram1778_run0 : Option (Grid 12) := box27686_26_gram1778_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1778_run0_eq : (box27686_26_gram1777_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b781b7a8b2a8b398b198b26591748793819397839873b573a27382735273ba81b7818741327097409140b19887a3b7938493b193819390739143537143717031)) = box27686_26_gram1778_run0 := by decide +kernel

private def box27686_26_gram1778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1778_run0.bind (run row27686Orientation.signs 3 0x52b6b573b732))).map Grid.toRows)
private def box27686_26_gram1778_run32 : Option (Grid 12) := box27686_26_gram1778_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1778_run32_eq : (box27686_26_gram1778_run0.bind (run row27686Orientation.signs 3 0x52b6b573b732)) = box27686_26_gram1778_run32 := by decide +kernel

private theorem box27686_26_gram1778_run : box27686_26_gram1777_left.bind (run row27686Orientation.signs 35 0x52b6b573b732b781b7a8b2a8b398b198b26591748793819397839873b573a27382735273ba81b7818741327097409140b19887a3b7938493b193819390739143537143717031) = box27686_26_gram1778_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b573b732b781b7a8b2a8b398b198b26591748793819397839873b573a27382735273ba81b7818741327097409140b19887a3b7938493b193819390739143537143717031 box27686_26_gram1778_run0_eq (box27686_26_gram1778_run32_eq)

def box27686_26_gram1778 : Tree 12 := .close 35 0x52b6b573b732b781b7a8b2a8b398b198b26591748793819397839873b573a27382735273ba81b7818741327097409140b19887a3b7938493b193819390739143537143717031
private theorem box27686_26_gram1778_checked : box27686_26_gram1778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1777_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1778_run (by decide +kernel)

private def box27686_26_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1777_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b781b281874132a0b398b198b265b184917498a397a382a38193a9839873b573a2738273527391732173a073b78184718741a3413270a9409740b19887a3b7938493b193819397839173a0739143537143717031))).map Grid.toRows)
private def box27686_26_gram1779_run0 : Option (Grid 12) := box27686_26_gram1779_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1779_run0_eq : (box27686_26_gram1777_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b781b281874132a0b398b198b265b184917498a397a382a38193a9839873b573a2738273527391732173a073b78184718741a3413270a9409740b19887a3b7938493b193819397839173a0739143537143717031)) = box27686_26_gram1779_run0 := by decide +kernel

private def box27686_26_gram1779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1779_run0.bind (run row27686Orientation.signs 13 0x52b6b573b732b781b281874132a0b398b198b265b184917498a3))).map Grid.toRows)
private def box27686_26_gram1779_run32 : Option (Grid 12) := box27686_26_gram1779_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1779_run32_eq : (box27686_26_gram1779_run0.bind (run row27686Orientation.signs 13 0x52b6b573b732b781b281874132a0b398b198b265b184917498a3)) = box27686_26_gram1779_run32 := by decide +kernel

private theorem box27686_26_gram1779_run : box27686_26_gram1777_right.bind (run row27686Orientation.signs 45 0x52b6b573b732b781b281874132a0b398b198b265b184917498a397a382a38193a9839873b573a2738273527391732173a073b78184718741a3413270a9409740b19887a3b7938493b193819397839173a0739143537143717031) = box27686_26_gram1779_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b573b732b781b281874132a0b398b198b265b184917498a397a382a38193a9839873b573a2738273527391732173a073b78184718741a3413270a9409740b19887a3b7938493b193819397839173a0739143537143717031 box27686_26_gram1779_run0_eq (box27686_26_gram1779_run32_eq)

def box27686_26_gram1779 : Tree 12 := .close 45 0x52b6b573b732b781b281874132a0b398b198b265b184917498a397a382a38193a9839873b573a2738273527391732173a073b78184718741a3413270a9409740b19887a3b7938493b193819397839173a0739143537143717031
private theorem box27686_26_gram1779_checked : box27686_26_gram1779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1777_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1779_run (by decide +kernel)

def box27686_26_gram1777 : Tree 12 := .split 24 0x90a39140b39898a3a983978398738471a9409840974084a787a380a3a073a051a3414031507375a1a471437197317031 3 7 (37794724737578) box27686_26_gram1778 box27686_26_gram1779
private theorem box27686_26_gram1777_checked : box27686_26_gram1777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1776_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1777_run box27686_26_gram1777_left_eq box27686_26_gram1777_right_eq box27686_26_gram1778_checked box27686_26_gram1779_checked

private def box27686_26_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1776_right.bind (run row27686Orientation.signs 20 0xa9409840849380738471984084a787a380a3a051a3415041403187a175a154a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1780_run0 : Option (Grid 12) := box27686_26_gram1780_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1780_run0_eq : (box27686_26_gram1776_right.bind (run row27686Orientation.signs 20 0xa9409840849380738471984084a787a380a3a051a3415041403187a175a154a1a471a37143717031)) = box27686_26_gram1780_run0 := by decide +kernel

private theorem box27686_26_gram1780_run : box27686_26_gram1776_right.bind (run row27686Orientation.signs 20 0xa9409840849380738471984084a787a380a3a051a3415041403187a175a154a1a471a37143717031) = box27686_26_gram1780_run0 :=
  box27686_26_gram1780_run0_eq

private def box27686_26_gram1780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1780_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1780_left : Option (Grid 12) := box27686_26_gram1780_leftRows.map Grid.ofRows
private theorem box27686_26_gram1780_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1780_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1780_left := by decide +kernel

private def box27686_26_gram1780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1780_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1780_right : Option (Grid 12) := box27686_26_gram1780_rightRows.map Grid.ofRows
private theorem box27686_26_gram1780_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1780_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1780_right := by decide +kernel

private def box27686_26_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1780_left.bind (run row27686Orientation.signs 32 0xa165a693a983a173a382618263727681826186b996b861a5819398739671a621862176219740914061a590a3819397839873827376928741a62192a0a9409740914061a587a392a390a38193a9839873a2732173a073a65363528471a34140313270a9409740914097a387a384935273a073914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram1781_run0 : Option (Grid 12) := box27686_26_gram1781_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1781_run0_eq : (box27686_26_gram1780_left.bind (run row27686Orientation.signs 32 0xa165a693a983a173a382618263727681826186b996b861a5819398739671a621862176219740914061a590a3819397839873827376928741a62192a0a9409740914061a587a392a390a38193a9839873a2732173a073a65363528471a34140313270a9409740914097a387a384935273a073914390436372a3715371437170313270)) = box27686_26_gram1781_run0 := by decide +kernel

private def box27686_26_gram1781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1781_run0.bind (run row27686Orientation.signs 32 0xa165a693a983a173a382618263727681826186b996b861a5819398739671a621862176219740914061a590a3819397839873827376928741a62192a0a94097409140))).map Grid.toRows)
private def box27686_26_gram1781_run32 : Option (Grid 12) := box27686_26_gram1781_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1781_run32_eq : (box27686_26_gram1781_run0.bind (run row27686Orientation.signs 32 0xa165a693a983a173a382618263727681826186b996b861a5819398739671a621862176219740914061a590a3819397839873827376928741a62192a0a94097409140)) = box27686_26_gram1781_run32 := by decide +kernel

private def box27686_26_gram1781_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1781_run32.bind (run row27686Orientation.signs 1 0xa165))).map Grid.toRows)
private def box27686_26_gram1781_run64 : Option (Grid 12) := box27686_26_gram1781_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1781_run64_eq : (box27686_26_gram1781_run32.bind (run row27686Orientation.signs 1 0xa165)) = box27686_26_gram1781_run64 := by decide +kernel

private theorem box27686_26_gram1781_run : box27686_26_gram1780_left.bind (run row27686Orientation.signs 65 0xa165a693a983a173a382618263727681826186b996b861a5819398739671a621862176219740914061a590a3819397839873827376928741a62192a0a9409740914061a587a392a390a38193a9839873a2732173a073a65363528471a34140313270a9409740914097a387a384935273a073914390436372a3715371437170313270) = box27686_26_gram1781_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xa165a693a983a173a382618263727681826186b996b861a5819398739671a621862176219740914061a590a3819397839873827376928741a62192a0a9409740914061a587a392a390a38193a9839873a2732173a073a65363528471a34140313270a9409740914097a387a384935273a073914390436372a3715371437170313270 box27686_26_gram1781_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xa165a693a983a173a382618263727681826186b996b861a5819398739671a621862176219740914061a590a3819397839873827376928741a62192a0a94097409140 box27686_26_gram1781_run32_eq (box27686_26_gram1781_run64_eq))

def box27686_26_gram1781 : Tree 12 := .close 65 0xa165a693a983a173a382618263727681826186b996b861a5819398739671a621862176219740914061a590a3819397839873827376928741a62192a0a9409740914061a587a392a390a38193a9839873a2732173a073a65363528471a34140313270a9409740914097a387a384935273a073914390436372a3715371437170313270
private theorem box27686_26_gram1781_checked : box27686_26_gram1781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1780_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1781_run (by decide +kernel)

private def box27686_26_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1780_right.bind (run row27686Orientation.signs 32 0x98b6967186b996b861a59671a6218621762161a581939873827376928741a6219740914061a592a39783a27381732173a65363528471403192a0327097a387a38493a9835273a073914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram1782_run0 : Option (Grid 12) := box27686_26_gram1782_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1782_run0_eq : (box27686_26_gram1780_right.bind (run row27686Orientation.signs 32 0x98b6967186b996b861a59671a6218621762161a581939873827376928741a6219740914061a592a39783a27381732173a65363528471403192a0327097a387a38493a9835273a073914390436372a3715371437170313270)) = box27686_26_gram1782_run0 := by decide +kernel

private def box27686_26_gram1782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1782_run0.bind (run row27686Orientation.signs 12 0x98b6967186b996b861a59671a6218621762161a581939873))).map Grid.toRows)
private def box27686_26_gram1782_run32 : Option (Grid 12) := box27686_26_gram1782_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1782_run32_eq : (box27686_26_gram1782_run0.bind (run row27686Orientation.signs 12 0x98b6967186b996b861a59671a6218621762161a581939873)) = box27686_26_gram1782_run32 := by decide +kernel

private theorem box27686_26_gram1782_run : box27686_26_gram1780_right.bind (run row27686Orientation.signs 44 0x98b6967186b996b861a59671a6218621762161a581939873827376928741a6219740914061a592a39783a27381732173a65363528471403192a0327097a387a38493a9835273a073914390436372a3715371437170313270) = box27686_26_gram1782_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967186b996b861a59671a6218621762161a581939873827376928741a6219740914061a592a39783a27381732173a65363528471403192a0327097a387a38493a9835273a073914390436372a3715371437170313270 box27686_26_gram1782_run0_eq (box27686_26_gram1782_run32_eq)

def box27686_26_gram1782 : Tree 12 := .close 44 0x98b6967186b996b861a59671a6218621762161a581939873827376928741a6219740914061a592a39783a27381732173a65363528471403192a0327097a387a38493a9835273a073914390436372a3715371437170313270
private theorem box27686_26_gram1782_checked : box27686_26_gram1782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1780_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1782_run (by decide +kernel)

def box27686_26_gram1780 : Tree 12 := .split 20 0xa9409840849380738471984084a787a380a3a051a3415041403187a175a154a1a471a37143717031 3 7 (37794724737578) box27686_26_gram1781 box27686_26_gram1782
private theorem box27686_26_gram1780_checked : box27686_26_gram1780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1776_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1780_run box27686_26_gram1780_left_eq box27686_26_gram1780_right_eq box27686_26_gram1781_checked box27686_26_gram1782_checked

def box27686_26_gram1776 : Tree 12 := .split 0 0x0 1 7 (-84002507784966) box27686_26_gram1777 box27686_26_gram1780
private theorem box27686_26_gram1776_checked : box27686_26_gram1776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1770_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1776_run box27686_26_gram1776_left_eq box27686_26_gram1776_right_eq box27686_26_gram1777_checked box27686_26_gram1780_checked

def box27686_26_gram1770 : Tree 12 := .split 5 0x40319230914343713270 1 10 (129547090978453) box27686_26_gram1771 box27686_26_gram1776
theorem box27686_26_gram1770_checked : box27686_26_gram1770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1756_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1770_run box27686_26_gram1770_left_eq box27686_26_gram1770_right_eq box27686_26_gram1771_checked box27686_26_gram1776_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
