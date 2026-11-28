module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram1713_run : box27686_25_gram1712_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1712_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1712_left

private def box27686_25_gram1713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1712_left 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1713_left : Option (Grid 12) := box27686_25_gram1713_leftRows.map Grid.ofRows
private theorem box27686_25_gram1713_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1712_left 0 0 1 7 (-83839848594067) false = box27686_25_gram1713_left := by decide +kernel

private def box27686_25_gram1713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1712_left 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1713_right : Option (Grid 12) := box27686_25_gram1713_rightRows.map Grid.ofRows
private theorem box27686_25_gram1713_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1712_left 0 0 1 7 (-83839848594067) true = box27686_25_gram1713_right := by decide +kernel

private def box27686_25_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1713_left.bind (run row27686Orientation.signs 10 0x927340313270507375a1a4716371437197317031))).map Grid.toRows)
private def box27686_25_gram1714_run0 : Option (Grid 12) := box27686_25_gram1714_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1714_run0_eq : (box27686_25_gram1713_left.bind (run row27686Orientation.signs 10 0x927340313270507375a1a4716371437197317031)) = box27686_25_gram1714_run0 := by decide +kernel

private theorem box27686_25_gram1714_run : box27686_25_gram1713_left.bind (run row27686Orientation.signs 10 0x927340313270507375a1a4716371437197317031) = box27686_25_gram1714_run0 :=
  box27686_25_gram1714_run0_eq

private def box27686_25_gram1714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1714_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1714_left : Option (Grid 12) := box27686_25_gram1714_leftRows.map Grid.ofRows
private theorem box27686_25_gram1714_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1714_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1714_left := by decide +kernel

private def box27686_25_gram1714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1714_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1714_right : Option (Grid 12) := box27686_25_gram1714_rightRows.map Grid.ofRows
private theorem box27686_25_gram1714_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1714_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1714_right := by decide +kernel

private def box27686_25_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1714_left.bind (run row27686Orientation.signs 12 0x984084938073984084a7a67587a3807375a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1715_run0 : Option (Grid 12) := box27686_25_gram1715_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1715_run0_eq : (box27686_25_gram1714_left.bind (run row27686Orientation.signs 12 0x984084938073984084a7a67587a3807375a1a471a051a341)) = box27686_25_gram1715_run0 := by decide +kernel

private theorem box27686_25_gram1715_run : box27686_25_gram1714_left.bind (run row27686Orientation.signs 12 0x984084938073984084a7a67587a3807375a1a471a051a341) = box27686_25_gram1715_run0 :=
  box27686_25_gram1715_run0_eq

private def box27686_25_gram1715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1715_run0 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram1715_left : Option (Grid 12) := box27686_25_gram1715_leftRows.map Grid.ofRows
private theorem box27686_25_gram1715_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1715_run0 0 0 3 7 (49200994107061) false = box27686_25_gram1715_left := by decide +kernel

private def box27686_25_gram1715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1715_run0 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram1715_right : Option (Grid 12) := box27686_25_gram1715_rightRows.map Grid.ofRows
private theorem box27686_25_gram1715_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1715_run0 0 0 3 7 (49200994107061) true = box27686_25_gram1715_right := by decide +kernel

private def box27686_25_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1715_left.bind (run row27686Orientation.signs 32 0x92659573956296719761762196b861a57692a621862192a086b961a596a38193987382736352a621a9409740914061a590a38793a2735273a6539672635232a0a940974087a392a390a3a9839873a27352732173a07376536372a34140313270a940974087a39143537143717031))).map Grid.toRows)
private def box27686_25_gram1716_run0 : Option (Grid 12) := box27686_25_gram1716_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1716_run0_eq : (box27686_25_gram1715_left.bind (run row27686Orientation.signs 32 0x92659573956296719761762196b861a57692a621862192a086b961a596a38193987382736352a621a9409740914061a590a38793a2735273a6539672635232a0a940974087a392a390a3a9839873a27352732173a07376536372a34140313270a940974087a39143537143717031)) = box27686_25_gram1716_run0 := by decide +kernel

private def box27686_25_gram1716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1716_run0.bind (run row27686Orientation.signs 23 0x92659573956296719761762196b861a57692a621862192a086b961a596a38193987382736352a621a94097409140))).map Grid.toRows)
private def box27686_25_gram1716_run32 : Option (Grid 12) := box27686_25_gram1716_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1716_run32_eq : (box27686_25_gram1716_run0.bind (run row27686Orientation.signs 23 0x92659573956296719761762196b861a57692a621862192a086b961a596a38193987382736352a621a94097409140)) = box27686_25_gram1716_run32 := by decide +kernel

private theorem box27686_25_gram1716_run : box27686_25_gram1715_left.bind (run row27686Orientation.signs 55 0x92659573956296719761762196b861a57692a621862192a086b961a596a38193987382736352a621a9409740914061a590a38793a2735273a6539672635232a0a940974087a392a390a3a9839873a27352732173a07376536372a34140313270a940974087a39143537143717031) = box27686_25_gram1716_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x92659573956296719761762196b861a57692a621862192a086b961a596a38193987382736352a621a9409740914061a590a38793a2735273a6539672635232a0a940974087a392a390a3a9839873a27352732173a07376536372a34140313270a940974087a39143537143717031 box27686_25_gram1716_run0_eq (box27686_25_gram1716_run32_eq)

def box27686_25_gram1716 : Tree 12 := .close 55 0x92659573956296719761762196b861a57692a621862192a086b961a596a38193987382736352a621a9409740914061a590a38793a2735273a6539672635232a0a940974087a392a390a3a9839873a27352732173a07376536372a34140313270a940974087a39143537143717031
private theorem box27686_25_gram1716_checked : box27686_25_gram1716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1715_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1716_run (by decide +kernel)

private def box27686_25_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1715_right.bind (run row27686Orientation.signs 20 0x827387939873527332a0a940974087a390a3a9832173a0736372a34140313270a940537143717031))).map Grid.toRows)
private def box27686_25_gram1717_run0 : Option (Grid 12) := box27686_25_gram1717_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1717_run0_eq : (box27686_25_gram1715_right.bind (run row27686Orientation.signs 20 0x827387939873527332a0a940974087a390a3a9832173a0736372a34140313270a940537143717031)) = box27686_25_gram1717_run0 := by decide +kernel

private theorem box27686_25_gram1717_run : box27686_25_gram1715_right.bind (run row27686Orientation.signs 20 0x827387939873527332a0a940974087a390a3a9832173a0736372a34140313270a940537143717031) = box27686_25_gram1717_run0 :=
  box27686_25_gram1717_run0_eq

private def box27686_25_gram1717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1717_run0 0 0 1 7 (-89510335018366) false).map Grid.toRows)
private def box27686_25_gram1717_left : Option (Grid 12) := box27686_25_gram1717_leftRows.map Grid.ofRows
private theorem box27686_25_gram1717_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1717_run0 0 0 1 7 (-89510335018366) false = box27686_25_gram1717_left := by decide +kernel

private def box27686_25_gram1717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1717_run0 0 0 1 7 (-89510335018366) true).map Grid.toRows)
private def box27686_25_gram1717_right : Option (Grid 12) := box27686_25_gram1717_rightRows.map Grid.ofRows
private theorem box27686_25_gram1717_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1717_run0 0 0 1 7 (-89510335018366) true = box27686_25_gram1717_right := by decide +kernel

private def box27686_25_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1717_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617598a397a382a3a98398739673a27382732173763295718741a3418621327084a761a587a396a384938193a653765391436352a471a37163715371437175317031))).map Grid.toRows)
private def box27686_25_gram1718_run0 : Option (Grid 12) := box27686_25_gram1718_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1718_run0_eq : (box27686_25_gram1717_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617598a397a382a3a98398739673a27382732173763295718741a3418621327084a761a587a396a384938193a653765391436352a471a37163715371437175317031)) = box27686_25_gram1718_run0 := by decide +kernel

private def box27686_25_gram1718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1718_run0.bind (run row27686Orientation.signs 5 0x862186b996b896756175))).map Grid.toRows)
private def box27686_25_gram1718_run32 : Option (Grid 12) := box27686_25_gram1718_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1718_run32_eq : (box27686_25_gram1718_run0.bind (run row27686Orientation.signs 5 0x862186b996b896756175)) = box27686_25_gram1718_run32 := by decide +kernel

private theorem box27686_25_gram1718_run : box27686_25_gram1717_left.bind (run row27686Orientation.signs 37 0x862186b996b89675617598a397a382a3a98398739673a27382732173763295718741a3418621327084a761a587a396a384938193a653765391436352a471a37163715371437175317031) = box27686_25_gram1718_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x862186b996b89675617598a397a382a3a98398739673a27382732173763295718741a3418621327084a761a587a396a384938193a653765391436352a471a37163715371437175317031 box27686_25_gram1718_run0_eq (box27686_25_gram1718_run32_eq)

def box27686_25_gram1718 : Tree 12 := .close 37 0x862186b996b89675617598a397a382a3a98398739673a27382732173763295718741a3418621327084a761a587a396a384938193a653765391436352a471a37163715371437175317031
private theorem box27686_25_gram1718_checked : box27686_25_gram1718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1717_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1718_run (by decide +kernel)

private def box27686_25_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1717_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675617597a382a3a98398739673a2738273217376329571a34186213270974086b961a587a396a38193a983a653765391439043635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram1719_run0 : Option (Grid 12) := box27686_25_gram1719_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1719_run0_eq : (box27686_25_gram1717_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675617597a382a3a98398739673a2738273217376329571a34186213270974086b961a587a396a38193a983a653765391439043635275a1a471a3716371537143717031)) = box27686_25_gram1719_run0 := by decide +kernel

private def box27686_25_gram1719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1719_run0.bind (run row27686Orientation.signs 7 0x81628132826186b996b896756175))).map Grid.toRows)
private def box27686_25_gram1719_run32 : Option (Grid 12) := box27686_25_gram1719_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1719_run32_eq : (box27686_25_gram1719_run0.bind (run row27686Orientation.signs 7 0x81628132826186b996b896756175)) = box27686_25_gram1719_run32 := by decide +kernel

private theorem box27686_25_gram1719_run : box27686_25_gram1717_right.bind (run row27686Orientation.signs 39 0x81628132826186b996b89675617597a382a3a98398739673a2738273217376329571a34186213270974086b961a587a396a38193a983a653765391439043635275a1a471a3716371537143717031) = box27686_25_gram1719_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x81628132826186b996b89675617597a382a3a98398739673a2738273217376329571a34186213270974086b961a587a396a38193a983a653765391439043635275a1a471a3716371537143717031 box27686_25_gram1719_run0_eq (box27686_25_gram1719_run32_eq)

def box27686_25_gram1719 : Tree 12 := .close 39 0x81628132826186b996b89675617597a382a3a98398739673a2738273217376329571a34186213270974086b961a587a396a38193a983a653765391439043635275a1a471a3716371537143717031
private theorem box27686_25_gram1719_checked : box27686_25_gram1719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1717_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1719_run (by decide +kernel)

def box27686_25_gram1717 : Tree 12 := .split 20 0x827387939873527332a0a940974087a390a3a9832173a0736372a34140313270a940537143717031 1 7 (-89510335018366) box27686_25_gram1718 box27686_25_gram1719
private theorem box27686_25_gram1717_checked : box27686_25_gram1717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1715_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1717_run box27686_25_gram1717_left_eq box27686_25_gram1717_right_eq box27686_25_gram1718_checked box27686_25_gram1719_checked

def box27686_25_gram1715 : Tree 12 := .split 12 0x984084938073984084a7a67587a3807375a1a471a051a341 3 7 (49200994107061) box27686_25_gram1716 box27686_25_gram1717
private theorem box27686_25_gram1715_checked : box27686_25_gram1715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1714_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1715_run box27686_25_gram1715_left_eq box27686_25_gram1715_right_eq box27686_25_gram1716_checked box27686_25_gram1717_checked

private def box27686_25_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1714_right.bind (run row27686Orientation.signs 20 0xa27332a090a3a2735371a34132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1720_run0 : Option (Grid 12) := box27686_25_gram1720_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1720_run0_eq : (box27686_25_gram1714_right.bind (run row27686Orientation.signs 20 0xa27332a090a3a2735371a34132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341)) = box27686_25_gram1720_run0 := by decide +kernel

private theorem box27686_25_gram1720_run : box27686_25_gram1714_right.bind (run row27686Orientation.signs 20 0xa27332a090a3a2735371a34132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341) = box27686_25_gram1720_run0 :=
  box27686_25_gram1720_run0_eq

private def box27686_25_gram1720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1720_run0 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram1720_left : Option (Grid 12) := box27686_25_gram1720_leftRows.map Grid.ofRows
private theorem box27686_25_gram1720_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1720_run0 0 0 3 7 (49200994107061) false = box27686_25_gram1720_left := by decide +kernel

private def box27686_25_gram1720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1720_run0 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram1720_right : Option (Grid 12) := box27686_25_gram1720_rightRows.map Grid.ofRows
private theorem box27686_25_gram1720_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1720_run0 0 0 3 7 (49200994107061) true = box27686_25_gram1720_right := by decide +kernel

private def box27686_25_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1720_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a6218621762186b996a561a596a3819398739573a621a9409740914061a590a3a2738273a65391437692967263529571a341403192a032a0a9409740914043a787a392a390a352732173a07376a26372a34140313270a94043a77031))).map Grid.toRows)
private def box27686_25_gram1721_run0 : Option (Grid 12) := box27686_25_gram1721_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1721_run0_eq : (box27686_25_gram1720_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a6218621762186b996a561a596a3819398739573a621a9409740914061a590a3a2738273a65391437692967263529571a341403192a032a0a9409740914043a787a392a390a352732173a07376a26372a34140313270a94043a77031)) = box27686_25_gram1721_run0 := by decide +kernel

private def box27686_25_gram1721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1721_run0.bind (run row27686Orientation.signs 21 0x8691862186b996b898b661a59671a6218621762186b996a561a596a3819398739573a621a94097409140))).map Grid.toRows)
private def box27686_25_gram1721_run32 : Option (Grid 12) := box27686_25_gram1721_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1721_run32_eq : (box27686_25_gram1721_run0.bind (run row27686Orientation.signs 21 0x8691862186b996b898b661a59671a6218621762186b996a561a596a3819398739573a621a94097409140)) = box27686_25_gram1721_run32 := by decide +kernel

private theorem box27686_25_gram1721_run : box27686_25_gram1720_left.bind (run row27686Orientation.signs 53 0x8691862186b996b898b661a59671a6218621762186b996a561a596a3819398739573a621a9409740914061a590a3a2738273a65391437692967263529571a341403192a032a0a9409740914043a787a392a390a352732173a07376a26372a34140313270a94043a77031) = box27686_25_gram1721_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x8691862186b996b898b661a59671a6218621762186b996a561a596a3819398739573a621a9409740914061a590a3a2738273a65391437692967263529571a341403192a032a0a9409740914043a787a392a390a352732173a07376a26372a34140313270a94043a77031 box27686_25_gram1721_run0_eq (box27686_25_gram1721_run32_eq)

def box27686_25_gram1721 : Tree 12 := .close 53 0x8691862186b996b898b661a59671a6218621762186b996a561a596a3819398739573a621a9409740914061a590a3a2738273a65391437692967263529571a341403192a032a0a9409740914043a787a392a390a352732173a07376a26372a34140313270a94043a77031
private theorem box27686_25_gram1721_checked : box27686_25_gram1721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1720_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1721_run (by decide +kernel)

private def box27686_25_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1720_right.bind (run row27686Orientation.signs 32 0x976276919761926196b898b661a598739671a62186217621974086b996a561a596a392a390a3819398739573a27382732173914376a2a62132a0a94097409540914043a761a587a390a3a2732173a073a6536352a34154315031403132a0a94043a7a2735273a073637263715371703132a0))).map Grid.toRows)
private def box27686_25_gram1722_run0 : Option (Grid 12) := box27686_25_gram1722_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1722_run0_eq : (box27686_25_gram1720_right.bind (run row27686Orientation.signs 32 0x976276919761926196b898b661a598739671a62186217621974086b996a561a596a392a390a3819398739573a27382732173914376a2a62132a0a94097409540914043a761a587a390a3a2732173a073a6536352a34154315031403132a0a94043a7a2735273a073637263715371703132a0)) = box27686_25_gram1722_run0 := by decide +kernel

private def box27686_25_gram1722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1722_run0.bind (run row27686Orientation.signs 25 0x976276919761926196b898b661a598739671a62186217621974086b996a561a596a392a390a3819398739573a27382732173))).map Grid.toRows)
private def box27686_25_gram1722_run32 : Option (Grid 12) := box27686_25_gram1722_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1722_run32_eq : (box27686_25_gram1722_run0.bind (run row27686Orientation.signs 25 0x976276919761926196b898b661a598739671a62186217621974086b996a561a596a392a390a3819398739573a27382732173)) = box27686_25_gram1722_run32 := by decide +kernel

private theorem box27686_25_gram1722_run : box27686_25_gram1720_right.bind (run row27686Orientation.signs 57 0x976276919761926196b898b661a598739671a62186217621974086b996a561a596a392a390a3819398739573a27382732173914376a2a62132a0a94097409540914043a761a587a390a3a2732173a073a6536352a34154315031403132a0a94043a7a2735273a073637263715371703132a0) = box27686_25_gram1722_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x976276919761926196b898b661a598739671a62186217621974086b996a561a596a392a390a3819398739573a27382732173914376a2a62132a0a94097409540914043a761a587a390a3a2732173a073a6536352a34154315031403132a0a94043a7a2735273a073637263715371703132a0 box27686_25_gram1722_run0_eq (box27686_25_gram1722_run32_eq)

def box27686_25_gram1722 : Tree 12 := .close 57 0x976276919761926196b898b661a598739671a62186217621974086b996a561a596a392a390a3819398739573a27382732173914376a2a62132a0a94097409540914043a761a587a390a3a2732173a073a6536352a34154315031403132a0a94043a7a2735273a073637263715371703132a0
private theorem box27686_25_gram1722_checked : box27686_25_gram1722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1720_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1722_run (by decide +kernel)

def box27686_25_gram1720 : Tree 12 := .split 20 0xa27332a090a3a2735371a34132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341 3 7 (49200994107061) box27686_25_gram1721 box27686_25_gram1722
private theorem box27686_25_gram1720_checked : box27686_25_gram1720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1714_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1720_run box27686_25_gram1720_left_eq box27686_25_gram1720_right_eq box27686_25_gram1721_checked box27686_25_gram1722_checked

def box27686_25_gram1714 : Tree 12 := .split 10 0x927340313270507375a1a4716371437197317031 1 10 (151885685685651) box27686_25_gram1715 box27686_25_gram1720
private theorem box27686_25_gram1714_checked : box27686_25_gram1714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1713_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1714_run box27686_25_gram1714_left_eq box27686_25_gram1714_right_eq box27686_25_gram1715_checked box27686_25_gram1720_checked

private def box27686_25_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1713_right.bind (run row27686Orientation.signs 4 0x3270637197317031))).map Grid.toRows)
private def box27686_25_gram1723_run0 : Option (Grid 12) := box27686_25_gram1723_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1723_run0_eq : (box27686_25_gram1713_right.bind (run row27686Orientation.signs 4 0x3270637197317031)) = box27686_25_gram1723_run0 := by decide +kernel

private theorem box27686_25_gram1723_run : box27686_25_gram1713_right.bind (run row27686Orientation.signs 4 0x3270637197317031) = box27686_25_gram1723_run0 :=
  box27686_25_gram1723_run0_eq

private def box27686_25_gram1723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1723_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1723_left : Option (Grid 12) := box27686_25_gram1723_leftRows.map Grid.ofRows
private theorem box27686_25_gram1723_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1723_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1723_left := by decide +kernel

private def box27686_25_gram1723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1723_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1723_right : Option (Grid 12) := box27686_25_gram1723_rightRows.map Grid.ofRows
private theorem box27686_25_gram1723_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1723_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1723_right := by decide +kernel

private def box27686_25_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1723_left.bind (run row27686Orientation.signs 5 0x87a3a34175a182a1a471))).map Grid.toRows)
private def box27686_25_gram1724_run0 : Option (Grid 12) := box27686_25_gram1724_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1724_run0_eq : (box27686_25_gram1723_left.bind (run row27686Orientation.signs 5 0x87a3a34175a182a1a471)) = box27686_25_gram1724_run0 := by decide +kernel

private theorem box27686_25_gram1724_run : box27686_25_gram1723_left.bind (run row27686Orientation.signs 5 0x87a3a34175a182a1a471) = box27686_25_gram1724_run0 :=
  box27686_25_gram1724_run0_eq

private def box27686_25_gram1724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1724_run0 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram1724_left : Option (Grid 12) := box27686_25_gram1724_leftRows.map Grid.ofRows
private theorem box27686_25_gram1724_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1724_run0 0 0 3 7 (49200994107061) false = box27686_25_gram1724_left := by decide +kernel

private def box27686_25_gram1724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1724_run0 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram1724_right : Option (Grid 12) := box27686_25_gram1724_rightRows.map Grid.ofRows
private theorem box27686_25_gram1724_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1724_run0 0 0 3 7 (49200994107061) true = box27686_25_gram1724_right := by decide +kernel

private def box27686_25_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1724_left.bind (run row27686Orientation.signs 32 0x86b996b898b6987396718621762186b961a587a38193987382739671a341a62176219740914061a54031a62143a761a5a621984084a761a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1725_run0 : Option (Grid 12) := box27686_25_gram1725_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1725_run0_eq : (box27686_25_gram1724_left.bind (run row27686Orientation.signs 32 0x86b996b898b6987396718621762186b961a587a38193987382739671a341a62176219740914061a54031a62143a761a5a621984084a761a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a3715371437170313270)) = box27686_25_gram1725_run0 := by decide +kernel

private def box27686_25_gram1725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1725_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6987396718621762186b961a587a38193987382739671a341a62176219740914061a54031))).map Grid.toRows)
private def box27686_25_gram1725_run32 : Option (Grid 12) := box27686_25_gram1725_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1725_run32_eq : (box27686_25_gram1725_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6987396718621762186b961a587a38193987382739671a341a62176219740914061a54031)) = box27686_25_gram1725_run32 := by decide +kernel

private theorem box27686_25_gram1725_run : box27686_25_gram1724_left.bind (run row27686Orientation.signs 53 0x86b996b898b6987396718621762186b961a587a38193987382739671a341a62176219740914061a54031a62143a761a5a621984084a761a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a3715371437170313270) = box27686_25_gram1725_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b6987396718621762186b961a587a38193987382739671a341a62176219740914061a54031a62143a761a5a621984084a761a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a3715371437170313270 box27686_25_gram1725_run0_eq (box27686_25_gram1725_run32_eq)

def box27686_25_gram1725 : Tree 12 := .close 53 0x86b996b898b6987396718621762186b961a587a38193987382739671a341a62176219740914061a54031a62143a761a5a621984084a761a587a38493a27321738073a6537653914390436352a34140313270984084a743a787a3527380736372a3715371437170313270
private theorem box27686_25_gram1725_checked : box27686_25_gram1725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1724_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1725_run (by decide +kernel)

private def box27686_25_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1724_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a58193987382739671a62176219740914061a587a3a2739143904376a2a3414031a62143a761a5a621984084a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a371537170313270))).map Grid.toRows)
private def box27686_25_gram1726_run0 : Option (Grid 12) := box27686_25_gram1726_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1726_run0_eq : (box27686_25_gram1724_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a58193987382739671a62176219740914061a587a3a2739143904376a2a3414031a62143a761a5a621984084a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a371537170313270)) = box27686_25_gram1726_run0 := by decide +kernel

private def box27686_25_gram1726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1726_run0.bind (run row27686Orientation.signs 19 0x96b898b696718621762186b961a58193987382739671a62176219740914061a587a3a2739143))).map Grid.toRows)
private def box27686_25_gram1726_run32 : Option (Grid 12) := box27686_25_gram1726_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1726_run32_eq : (box27686_25_gram1726_run0.bind (run row27686Orientation.signs 19 0x96b898b696718621762186b961a58193987382739671a62176219740914061a587a3a2739143)) = box27686_25_gram1726_run32 := by decide +kernel

private theorem box27686_25_gram1726_run : box27686_25_gram1724_right.bind (run row27686Orientation.signs 51 0x96b898b696718621762186b961a58193987382739671a62176219740914061a587a3a2739143904376a2a3414031a62143a761a5a621984084a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a371537170313270) = box27686_25_gram1726_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x96b898b696718621762186b961a58193987382739671a62176219740914061a587a3a2739143904376a2a3414031a62143a761a5a621984084a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a371537170313270 box27686_25_gram1726_run0_eq (box27686_25_gram1726_run32_eq)

def box27686_25_gram1726 : Tree 12 := .close 51 0x96b898b696718621762186b961a58193987382739671a62176219740914061a587a3a2739143904376a2a3414031a62143a761a5a621984084a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a371537170313270
private theorem box27686_25_gram1726_checked : box27686_25_gram1726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1724_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1726_run (by decide +kernel)

def box27686_25_gram1724 : Tree 12 := .split 5 0x87a3a34175a182a1a471 3 7 (49200994107061) box27686_25_gram1725 box27686_25_gram1726
private theorem box27686_25_gram1724_checked : box27686_25_gram1724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1723_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1724_run box27686_25_gram1724_left_eq box27686_25_gram1724_right_eq box27686_25_gram1725_checked box27686_25_gram1726_checked

private def box27686_25_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1723_right.bind (run row27686Orientation.signs 17 0xa34176a2984084a743a787a380a3a273a073a341403143a7a67587a175a1a471a341))).map Grid.toRows)
private def box27686_25_gram1727_run0 : Option (Grid 12) := box27686_25_gram1727_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1727_run0_eq : (box27686_25_gram1723_right.bind (run row27686Orientation.signs 17 0xa34176a2984084a743a787a380a3a273a073a341403143a7a67587a175a1a471a341)) = box27686_25_gram1727_run0 := by decide +kernel

private theorem box27686_25_gram1727_run : box27686_25_gram1723_right.bind (run row27686Orientation.signs 17 0xa34176a2984084a743a787a380a3a273a073a341403143a7a67587a175a1a471a341) = box27686_25_gram1727_run0 :=
  box27686_25_gram1727_run0_eq

private def box27686_25_gram1727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1727_run0 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram1727_left : Option (Grid 12) := box27686_25_gram1727_leftRows.map Grid.ofRows
private theorem box27686_25_gram1727_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1727_run0 0 0 3 7 (49200994107061) false = box27686_25_gram1727_left := by decide +kernel

private def box27686_25_gram1727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1727_run0 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram1727_right : Option (Grid 12) := box27686_25_gram1727_rightRows.map Grid.ofRows
private theorem box27686_25_gram1727_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1727_run0 0 0 3 7 (49200994107061) true = box27686_25_gram1727_right := by decide +kernel

private def box27686_25_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1727_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996a561a596a38193987382739571a621a9409740914061a5a2732173a073a653914390436352a3414031327043a787a352736372537170313270))).map Grid.toRows)
private def box27686_25_gram1728_run0 : Option (Grid 12) := box27686_25_gram1728_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1728_run0_eq : (box27686_25_gram1727_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996a561a596a38193987382739571a621a9409740914061a5a2732173a073a653914390436352a3414031327043a787a352736372537170313270)) = box27686_25_gram1728_run0 := by decide +kernel

private def box27686_25_gram1728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1728_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671))).map Grid.toRows)
private def box27686_25_gram1728_run32 : Option (Grid 12) := box27686_25_gram1728_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1728_run32_eq : (box27686_25_gram1728_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671)) = box27686_25_gram1728_run32 := by decide +kernel

private theorem box27686_25_gram1728_run : box27686_25_gram1727_left.bind (run row27686Orientation.signs 36 0x86b996b898b696718621762186b996a561a596a38193987382739571a621a9409740914061a5a2732173a073a653914390436352a3414031327043a787a352736372537170313270) = box27686_25_gram1728_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696718621762186b996a561a596a38193987382739571a621a9409740914061a5a2732173a073a653914390436352a3414031327043a787a352736372537170313270 box27686_25_gram1728_run0_eq (box27686_25_gram1728_run32_eq)

def box27686_25_gram1728 : Tree 12 := .close 36 0x86b996b898b696718621762186b996a561a596a38193987382739571a621a9409740914061a5a2732173a073a653914390436352a3414031327043a787a352736372537170313270
private theorem box27686_25_gram1728_checked : box27686_25_gram1728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1727_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1728_run (by decide +kernel)

private def box27686_25_gram1729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1727_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996a561a596a38193987382739571a621a940974061a587a3a2732173a073a6539143904363524031327043a752736372537170313270))).map Grid.toRows)
private def box27686_25_gram1729_run0 : Option (Grid 12) := box27686_25_gram1729_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1729_run0_eq : (box27686_25_gram1727_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996a561a596a38193987382739571a621a940974061a587a3a2732173a073a6539143904363524031327043a752736372537170313270)) = box27686_25_gram1729_run0 := by decide +kernel

private def box27686_25_gram1729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1729_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_25_gram1729_run32 : Option (Grid 12) := box27686_25_gram1729_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1729_run32_eq : (box27686_25_gram1729_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_25_gram1729_run32 := by decide +kernel

private theorem box27686_25_gram1729_run : box27686_25_gram1727_right.bind (run row27686Orientation.signs 34 0x86b996b898b696718621762186b996a561a596a38193987382739571a621a940974061a587a3a2732173a073a6539143904363524031327043a752736372537170313270) = box27686_25_gram1729_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b898b696718621762186b996a561a596a38193987382739571a621a940974061a587a3a2732173a073a6539143904363524031327043a752736372537170313270 box27686_25_gram1729_run0_eq (box27686_25_gram1729_run32_eq)

def box27686_25_gram1729 : Tree 12 := .close 34 0x86b996b898b696718621762186b996a561a596a38193987382739571a621a940974061a587a3a2732173a073a6539143904363524031327043a752736372537170313270
private theorem box27686_25_gram1729_checked : box27686_25_gram1729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1727_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1729_run (by decide +kernel)

def box27686_25_gram1727 : Tree 12 := .split 17 0xa34176a2984084a743a787a380a3a273a073a341403143a7a67587a175a1a471a341 3 7 (49200994107061) box27686_25_gram1728 box27686_25_gram1729
private theorem box27686_25_gram1727_checked : box27686_25_gram1727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1723_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1727_run box27686_25_gram1727_left_eq box27686_25_gram1727_right_eq box27686_25_gram1728_checked box27686_25_gram1729_checked

def box27686_25_gram1723 : Tree 12 := .split 4 0x3270637197317031 1 10 (151885685685651) box27686_25_gram1724 box27686_25_gram1727
private theorem box27686_25_gram1723_checked : box27686_25_gram1723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1713_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1723_run box27686_25_gram1723_left_eq box27686_25_gram1723_right_eq box27686_25_gram1724_checked box27686_25_gram1727_checked

def box27686_25_gram1713 : Tree 12 := .split 0 0x0 1 7 (-83839848594067) box27686_25_gram1714 box27686_25_gram1723
theorem box27686_25_gram1713_checked : box27686_25_gram1713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1712_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1713_run box27686_25_gram1713_left_eq box27686_25_gram1713_right_eq box27686_25_gram1714_checked box27686_25_gram1723_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
