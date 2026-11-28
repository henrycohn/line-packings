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
private def box27686_26_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1715_left.bind (run row27686Orientation.signs 11 0x73213210213032102130321021309174327170417531))).map Grid.toRows)
private def box27686_26_gram1716_run0 : Option (Grid 12) := box27686_26_gram1716_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1716_run0_eq : (box27686_26_gram1715_left.bind (run row27686Orientation.signs 11 0x73213210213032102130321021309174327170417531)) = box27686_26_gram1716_run0 := by decide +kernel

private theorem box27686_26_gram1716_run : box27686_26_gram1715_left.bind (run row27686Orientation.signs 11 0x73213210213032102130321021309174327170417531) = box27686_26_gram1716_run0 :=
  box27686_26_gram1716_run0_eq

private def box27686_26_gram1716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1716_run0 0 0 1 10 (163502023937161) false).map Grid.toRows)
private def box27686_26_gram1716_left : Option (Grid 12) := box27686_26_gram1716_leftRows.map Grid.ofRows
private theorem box27686_26_gram1716_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1716_run0 0 0 1 10 (163502023937161) false = box27686_26_gram1716_left := by decide +kernel

private def box27686_26_gram1716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1716_run0 0 0 1 10 (163502023937161) true).map Grid.toRows)
private def box27686_26_gram1716_right : Option (Grid 12) := box27686_26_gram1716_rightRows.map Grid.ofRows
private theorem box27686_26_gram1716_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1716_run0 0 0 1 10 (163502023937161) true = box27686_26_gram1716_right := by decide +kernel

private theorem box27686_26_gram1717_run : box27686_26_gram1716_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1716_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1716_left

private def box27686_26_gram1717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1716_left 0 0 3 7 (63964727207250) false).map Grid.toRows)
private def box27686_26_gram1717_left : Option (Grid 12) := box27686_26_gram1717_leftRows.map Grid.ofRows
private theorem box27686_26_gram1717_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1716_left 0 0 3 7 (63964727207250) false = box27686_26_gram1717_left := by decide +kernel

private def box27686_26_gram1717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1716_left 0 0 3 7 (63964727207250) true).map Grid.toRows)
private def box27686_26_gram1717_right : Option (Grid 12) := box27686_26_gram1717_rightRows.map Grid.ofRows
private theorem box27686_26_gram1717_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1716_left 0 0 3 7 (63964727207250) true = box27686_26_gram1717_right := by decide +kernel

private theorem box27686_26_gram1718_run : box27686_26_gram1717_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1717_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1717_left

private def box27686_26_gram1718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1717_left 0 0 1 7 (-148529642903000) false).map Grid.toRows)
private def box27686_26_gram1718_left : Option (Grid 12) := box27686_26_gram1718_leftRows.map Grid.ofRows
private theorem box27686_26_gram1718_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1717_left 0 0 1 7 (-148529642903000) false = box27686_26_gram1718_left := by decide +kernel

private def box27686_26_gram1718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1717_left 0 0 1 7 (-148529642903000) true).map Grid.toRows)
private def box27686_26_gram1718_right : Option (Grid 12) := box27686_26_gram1718_rightRows.map Grid.ofRows
private theorem box27686_26_gram1718_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1717_left 0 0 1 7 (-148529642903000) true = box27686_26_gram1718_right := by decide +kernel

private def box27686_26_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1718_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_26_gram1719_run0 : Option (Grid 12) := box27686_26_gram1719_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1719_run0_eq : (box27686_26_gram1718_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_26_gram1719_run0 := by decide +kernel

private theorem box27686_26_gram1719_run : box27686_26_gram1718_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_26_gram1719_run0 :=
  box27686_26_gram1719_run0_eq

def box27686_26_gram1719 : Tree 12 := .close 1 0x3271
private theorem box27686_26_gram1719_checked : box27686_26_gram1719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1718_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1719_run (by decide +kernel)

private def box27686_26_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1718_right.bind (run row27686Orientation.signs 7 0x43519541a97454a1a47143719741))).map Grid.toRows)
private def box27686_26_gram1720_run0 : Option (Grid 12) := box27686_26_gram1720_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1720_run0_eq : (box27686_26_gram1718_right.bind (run row27686Orientation.signs 7 0x43519541a97454a1a47143719741)) = box27686_26_gram1720_run0 := by decide +kernel

private theorem box27686_26_gram1720_run : box27686_26_gram1718_right.bind (run row27686Orientation.signs 7 0x43519541a97454a1a47143719741) = box27686_26_gram1720_run0 :=
  box27686_26_gram1720_run0_eq

private def box27686_26_gram1720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1720_run0 0 0 1 10 (140865401964689) false).map Grid.toRows)
private def box27686_26_gram1720_left : Option (Grid 12) := box27686_26_gram1720_leftRows.map Grid.ofRows
private theorem box27686_26_gram1720_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1720_run0 0 0 1 10 (140865401964689) false = box27686_26_gram1720_left := by decide +kernel

private def box27686_26_gram1720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1720_run0 0 0 1 10 (140865401964689) true).map Grid.toRows)
private def box27686_26_gram1720_right : Option (Grid 12) := box27686_26_gram1720_rightRows.map Grid.ofRows
private theorem box27686_26_gram1720_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1720_run0 0 0 1 10 (140865401964689) true = box27686_26_gram1720_right := by decide +kernel

private def box27686_26_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1720_left.bind (run row27686Orientation.signs 8 0xa051504140314351a34175a154a1a471))).map Grid.toRows)
private def box27686_26_gram1721_run0 : Option (Grid 12) := box27686_26_gram1721_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1721_run0_eq : (box27686_26_gram1720_left.bind (run row27686Orientation.signs 8 0xa051504140314351a34175a154a1a471)) = box27686_26_gram1721_run0 := by decide +kernel

private theorem box27686_26_gram1721_run : box27686_26_gram1720_left.bind (run row27686Orientation.signs 8 0xa051504140314351a34175a154a1a471) = box27686_26_gram1721_run0 :=
  box27686_26_gram1721_run0_eq

private def box27686_26_gram1721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1721_run0 0 0 3 7 (42035904775283) false).map Grid.toRows)
private def box27686_26_gram1721_left : Option (Grid 12) := box27686_26_gram1721_leftRows.map Grid.ofRows
private theorem box27686_26_gram1721_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1721_run0 0 0 3 7 (42035904775283) false = box27686_26_gram1721_left := by decide +kernel

private def box27686_26_gram1721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1721_run0 0 0 3 7 (42035904775283) true).map Grid.toRows)
private def box27686_26_gram1721_right : Option (Grid 12) := box27686_26_gram1721_rightRows.map Grid.ofRows
private theorem box27686_26_gram1721_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1721_run0 0 0 3 7 (42035904775283) true = box27686_26_gram1721_right := by decide +kernel

private def box27686_26_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1721_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_26_gram1722_run0 : Option (Grid 12) := box27686_26_gram1722_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1722_run0_eq : (box27686_26_gram1721_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_26_gram1722_run0 := by decide +kernel

private theorem box27686_26_gram1722_run : box27686_26_gram1721_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_26_gram1722_run0 :=
  box27686_26_gram1722_run0_eq

private def box27686_26_gram1722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1722_run0 0 0 1 7 (-133162140048774) false).map Grid.toRows)
private def box27686_26_gram1722_left : Option (Grid 12) := box27686_26_gram1722_leftRows.map Grid.ofRows
private theorem box27686_26_gram1722_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1722_run0 0 0 1 7 (-133162140048774) false = box27686_26_gram1722_left := by decide +kernel

private def box27686_26_gram1722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1722_run0 0 0 1 7 (-133162140048774) true).map Grid.toRows)
private def box27686_26_gram1722_right : Option (Grid 12) := box27686_26_gram1722_rightRows.map Grid.ofRows
private theorem box27686_26_gram1722_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1722_run0 0 0 1 7 (-133162140048774) true = box27686_26_gram1722_right := by decide +kernel

private def box27686_26_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1722_left.bind (run row27686Orientation.signs 32 0x9721974092309130321040a990a492a3a983a27392739073a341a4909870a9409740a37587a375a380a3a983a07390735371a34140319870974021303210a37580a391732173a07375a1a47153714371327175317031))).map Grid.toRows)
private def box27686_26_gram1723_run0 : Option (Grid 12) := box27686_26_gram1723_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1723_run0_eq : (box27686_26_gram1722_left.bind (run row27686Orientation.signs 32 0x9721974092309130321040a990a492a3a983a27392739073a341a4909870a9409740a37587a375a380a3a983a07390735371a34140319870974021303210a37580a391732173a07375a1a47153714371327175317031)) = box27686_26_gram1723_run0 := by decide +kernel

private def box27686_26_gram1723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1723_run0.bind (run row27686Orientation.signs 11 0x9721974092309130321040a990a492a3a983a2739273))).map Grid.toRows)
private def box27686_26_gram1723_run32 : Option (Grid 12) := box27686_26_gram1723_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1723_run32_eq : (box27686_26_gram1723_run0.bind (run row27686Orientation.signs 11 0x9721974092309130321040a990a492a3a983a2739273)) = box27686_26_gram1723_run32 := by decide +kernel

private theorem box27686_26_gram1723_run : box27686_26_gram1722_left.bind (run row27686Orientation.signs 43 0x9721974092309130321040a990a492a3a983a27392739073a341a4909870a9409740a37587a375a380a3a983a07390735371a34140319870974021303210a37580a391732173a07375a1a47153714371327175317031) = box27686_26_gram1723_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x9721974092309130321040a990a492a3a983a27392739073a341a4909870a9409740a37587a375a380a3a983a07390735371a34140319870974021303210a37580a391732173a07375a1a47153714371327175317031 box27686_26_gram1723_run0_eq (box27686_26_gram1723_run32_eq)

def box27686_26_gram1723 : Tree 12 := .close 43 0x9721974092309130321040a990a492a3a983a27392739073a341a4909870a9409740a37587a375a380a3a983a07390735371a34140319870974021303210a37580a391732173a07375a1a47153714371327175317031
private theorem box27686_26_gram1723_checked : box27686_26_gram1723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1722_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1723_run (by decide +kernel)

private def box27686_26_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1722_right.bind (run row27686Orientation.signs 11 0x9073a9409740a07370515041403175a1a47143717031))).map Grid.toRows)
private def box27686_26_gram1724_run0 : Option (Grid 12) := box27686_26_gram1724_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1724_run0_eq : (box27686_26_gram1722_right.bind (run row27686Orientation.signs 11 0x9073a9409740a07370515041403175a1a47143717031)) = box27686_26_gram1724_run0 := by decide +kernel

private theorem box27686_26_gram1724_run : box27686_26_gram1722_right.bind (run row27686Orientation.signs 11 0x9073a9409740a07370515041403175a1a47143717031) = box27686_26_gram1724_run0 :=
  box27686_26_gram1724_run0_eq

private def box27686_26_gram1724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1724_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram1724_left : Option (Grid 12) := box27686_26_gram1724_leftRows.map Grid.ofRows
private theorem box27686_26_gram1724_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1724_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1724_left := by decide +kernel

private def box27686_26_gram1724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1724_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram1724_right : Option (Grid 12) := box27686_26_gram1724_rightRows.map Grid.ofRows
private theorem box27686_26_gram1724_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1724_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1724_right := by decide +kernel

private def box27686_26_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1724_left.bind (run row27686Orientation.signs 10 0xa983a3419870a94087a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_26_gram1725_run0 : Option (Grid 12) := box27686_26_gram1725_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1725_run0_eq : (box27686_26_gram1724_left.bind (run row27686Orientation.signs 10 0xa983a3419870a94087a380a3a073a471a051a341)) = box27686_26_gram1725_run0 := by decide +kernel

private theorem box27686_26_gram1725_run : box27686_26_gram1724_left.bind (run row27686Orientation.signs 10 0xa983a3419870a94087a380a3a073a471a051a341) = box27686_26_gram1725_run0 :=
  box27686_26_gram1725_run0_eq

def box27686_26_gram1725 : Tree 12 := .close 10 0xa983a3419870a94087a380a3a073a471a051a341
private theorem box27686_26_gram1725_checked : box27686_26_gram1725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1724_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1725_run (by decide +kernel)

private def box27686_26_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1724_right.bind (run row27686Orientation.signs 14 0xa094a983a34198a0a49090a380a3a983a073a34198a3a471a051a341))).map Grid.toRows)
private def box27686_26_gram1726_run0 : Option (Grid 12) := box27686_26_gram1726_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1726_run0_eq : (box27686_26_gram1724_right.bind (run row27686Orientation.signs 14 0xa094a983a34198a0a49090a380a3a983a073a34198a3a471a051a341)) = box27686_26_gram1726_run0 := by decide +kernel

private theorem box27686_26_gram1726_run : box27686_26_gram1724_right.bind (run row27686Orientation.signs 14 0xa094a983a34198a0a49090a380a3a983a073a34198a3a471a051a341) = box27686_26_gram1726_run0 :=
  box27686_26_gram1726_run0_eq

def box27686_26_gram1726 : Tree 12 := .close 14 0xa094a983a34198a0a49090a380a3a983a073a34198a3a471a051a341
private theorem box27686_26_gram1726_checked : box27686_26_gram1726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1724_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1726_run (by decide +kernel)

def box27686_26_gram1724 : Tree 12 := .split 11 0x9073a9409740a07370515041403175a1a47143717031 1 10 (129547090978453) box27686_26_gram1725 box27686_26_gram1726
private theorem box27686_26_gram1724_checked : box27686_26_gram1724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1722_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1724_run box27686_26_gram1724_left_eq box27686_26_gram1724_right_eq box27686_26_gram1725_checked box27686_26_gram1726_checked

def box27686_26_gram1722 : Tree 12 := .split 1 0x87a3 1 7 (-133162140048774) box27686_26_gram1723 box27686_26_gram1724
private theorem box27686_26_gram1722_checked : box27686_26_gram1722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1721_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1722_run box27686_26_gram1722_left_eq box27686_26_gram1722_right_eq box27686_26_gram1723_checked box27686_26_gram1724_checked

private def box27686_26_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1721_right.bind (run row27686Orientation.signs 32 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130321061a5a37575a38193a27380737132703254a1a47143714351a34170314031a621532198a0a49098702130321061a5a37587a375a3a983a2738073713254a152a1a47143714351a341a6215321a4909870a940974021303210a37587a375a3a983a27361737132703252a154714351532198709740213063203210a37587a375a3a273a073807352a15471a341403153216021213061203210a37587a375a3a27352a14351a34121303210a375a27391732173547153714371327175317031))).map Grid.toRows)
private def box27686_26_gram1727_run0 : Option (Grid 12) := box27686_26_gram1727_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1727_run0_eq : (box27686_26_gram1721_right.bind (run row27686Orientation.signs 32 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130321061a5a37575a38193a27380737132703254a1a47143714351a34170314031a621532198a0a49098702130321061a5a37587a375a3a983a2738073713254a152a1a47143714351a341a6215321a4909870a940974021303210a37587a375a3a983a27361737132703252a154714351532198709740213063203210a37587a375a3a273a073807352a15471a341403153216021213061203210a37587a375a3a27352a14351a34121303210a375a27391732173547153714371327175317031)) = box27686_26_gram1727_run0 := by decide +kernel

private def box27686_26_gram1727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1727_run0.bind (run row27686Orientation.signs 32 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130321061a5a37575a38193a27380737132703254a1a47143714351a34170314031a621532198a0a49098702130321061a5a37587a375a3a983a2738073713254a152a1a47143714351a341a6215321a4909870a940974021303210a37587a375a3a983a27361737132703252a154714351532198709740213063203210a37587a3))).map Grid.toRows)
private def box27686_26_gram1727_run32 : Option (Grid 12) := box27686_26_gram1727_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1727_run32_eq : (box27686_26_gram1727_run0.bind (run row27686Orientation.signs 32 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130321061a5a37575a38193a27380737132703254a1a47143714351a34170314031a621532198a0a49098702130321061a5a37587a375a3a983a2738073713254a152a1a47143714351a341a6215321a4909870a940974021303210a37587a375a3a983a27361737132703252a154714351532198709740213063203210a37587a3)) = box27686_26_gram1727_run32 := by decide +kernel

private def box27686_26_gram1727_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1727_run32.bind (run row27686Orientation.signs 32 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130321061a5a37575a38193a27380737132703254a1a47143714351a34170314031a621532198a0a49098702130321061a5a37587a375a3a983a2738073713254a1))).map Grid.toRows)
private def box27686_26_gram1727_run64 : Option (Grid 12) := box27686_26_gram1727_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1727_run64_eq : (box27686_26_gram1727_run32.bind (run row27686Orientation.signs 32 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130321061a5a37575a38193a27380737132703254a1a47143714351a34170314031a621532198a0a49098702130321061a5a37587a375a3a983a2738073713254a1)) = box27686_26_gram1727_run64 := by decide +kernel

private def box27686_26_gram1727_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1727_run64.bind (run row27686Orientation.signs 32 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130))).map Grid.toRows)
private def box27686_26_gram1727_run96 : Option (Grid 12) := box27686_26_gram1727_run96Rows.map Grid.ofRows
private theorem box27686_26_gram1727_run96_eq : (box27686_26_gram1727_run64.bind (run row27686Orientation.signs 32 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130)) = box27686_26_gram1727_run96 := by decide +kernel

private def box27686_26_gram1727_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1727_run96.bind (run row27686Orientation.signs 14 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a3))).map Grid.toRows)
private def box27686_26_gram1727_run128 : Option (Grid 12) := box27686_26_gram1727_run128Rows.map Grid.ofRows
private theorem box27686_26_gram1727_run128_eq : (box27686_26_gram1727_run96.bind (run row27686Orientation.signs 14 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a3)) = box27686_26_gram1727_run128 := by decide +kernel

private theorem box27686_26_gram1727_run : box27686_26_gram1721_right.bind (run row27686Orientation.signs 142 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130321061a5a37575a38193a27380737132703254a1a47143714351a34170314031a621532198a0a49098702130321061a5a37587a375a3a983a2738073713254a152a1a47143714351a341a6215321a4909870a940974021303210a37587a375a3a983a27361737132703252a154714351532198709740213063203210a37587a375a3a273a073807352a15471a341403153216021213061203210a37587a375a3a27352a14351a34121303210a375a27391732173547153714371327175317031) = box27686_26_gram1727_run128 :=
  run_from_eq row27686Orientation.signs 32 110 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130321061a5a37575a38193a27380737132703254a1a47143714351a34170314031a621532198a0a49098702130321061a5a37587a375a3a983a2738073713254a152a1a47143714351a341a6215321a4909870a940974021303210a37587a375a3a983a27361737132703252a154714351532198709740213063203210a37587a375a3a273a073807352a15471a341403153216021213061203210a37587a375a3a27352a14351a34121303210a375a27391732173547153714371327175317031 box27686_26_gram1727_run0_eq (run_from_eq row27686Orientation.signs 32 78 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130321061a5a37575a38193a27380737132703254a1a47143714351a34170314031a621532198a0a49098702130321061a5a37587a375a3a983a2738073713254a152a1a47143714351a341a6215321a4909870a940974021303210a37587a375a3a983a27361737132703252a154714351532198709740213063203210a37587a3 box27686_26_gram1727_run32_eq (run_from_eq row27686Orientation.signs 32 46 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130321061a5a37575a38193a27380737132703254a1a47143714351a34170314031a621532198a0a49098702130321061a5a37587a375a3a983a2738073713254a1 box27686_26_gram1727_run64_eq (run_from_eq row27686Orientation.signs 32 14 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130 box27686_26_gram1727_run96_eq (box27686_26_gram1727_run128_eq))))

def box27686_26_gram1727 : Tree 12 := .close 142 0x75a3a382537132718261754186b996b854a771a561a5a375a17475a398739673a2738273a341a6218621632187a0a490974086b961a5a37575a3a98398739673a2738273a073807376324351a34170314031a621632187a097402130321061a5a37575a38193a27380737132703254a1a47143714351a34170314031a621532198a0a49098702130321061a5a37587a375a3a983a2738073713254a152a1a47143714351a341a6215321a4909870a940974021303210a37587a375a3a983a27361737132703252a154714351532198709740213063203210a37587a375a3a273a073807352a15471a341403153216021213061203210a37587a375a3a27352a14351a34121303210a375a27391732173547153714371327175317031
private theorem box27686_26_gram1727_checked : box27686_26_gram1727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1721_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1727_run (by decide +kernel)

def box27686_26_gram1721 : Tree 12 := .split 8 0xa051504140314351a34175a154a1a471 3 7 (42035904775283) box27686_26_gram1722 box27686_26_gram1727
private theorem box27686_26_gram1721_checked : box27686_26_gram1721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1720_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1721_run box27686_26_gram1721_left_eq box27686_26_gram1721_right_eq box27686_26_gram1722_checked box27686_26_gram1727_checked

private def box27686_26_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1720_right.bind (run row27686Orientation.signs 3 0xa34175a1a471))).map Grid.toRows)
private def box27686_26_gram1728_run0 : Option (Grid 12) := box27686_26_gram1728_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1728_run0_eq : (box27686_26_gram1720_right.bind (run row27686Orientation.signs 3 0xa34175a1a471)) = box27686_26_gram1728_run0 := by decide +kernel

private theorem box27686_26_gram1728_run : box27686_26_gram1720_right.bind (run row27686Orientation.signs 3 0xa34175a1a471) = box27686_26_gram1728_run0 :=
  box27686_26_gram1728_run0_eq

private def box27686_26_gram1728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1728_run0 0 0 3 7 (41022002389729) false).map Grid.toRows)
private def box27686_26_gram1728_left : Option (Grid 12) := box27686_26_gram1728_leftRows.map Grid.ofRows
private theorem box27686_26_gram1728_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1728_run0 0 0 3 7 (41022002389729) false = box27686_26_gram1728_left := by decide +kernel

private def box27686_26_gram1728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1728_run0 0 0 3 7 (41022002389729) true).map Grid.toRows)
private def box27686_26_gram1728_right : Option (Grid 12) := box27686_26_gram1728_rightRows.map Grid.ofRows
private theorem box27686_26_gram1728_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1728_run0 0 0 3 7 (41022002389729) true = box27686_26_gram1728_right := by decide +kernel

private def box27686_26_gram1729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1728_left.bind (run row27686Orientation.signs 7 0x4031435150735471537175a37031))).map Grid.toRows)
private def box27686_26_gram1729_run0 : Option (Grid 12) := box27686_26_gram1729_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1729_run0_eq : (box27686_26_gram1728_left.bind (run row27686Orientation.signs 7 0x4031435150735471537175a37031)) = box27686_26_gram1729_run0 := by decide +kernel

private theorem box27686_26_gram1729_run : box27686_26_gram1728_left.bind (run row27686Orientation.signs 7 0x4031435150735471537175a37031) = box27686_26_gram1729_run0 :=
  box27686_26_gram1729_run0_eq

private def box27686_26_gram1729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1729_run0 0 0 1 7 (-133162140048774) false).map Grid.toRows)
private def box27686_26_gram1729_left : Option (Grid 12) := box27686_26_gram1729_leftRows.map Grid.ofRows
private theorem box27686_26_gram1729_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1729_run0 0 0 1 7 (-133162140048774) false = box27686_26_gram1729_left := by decide +kernel

private def box27686_26_gram1729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1729_run0 0 0 1 7 (-133162140048774) true).map Grid.toRows)
private def box27686_26_gram1729_right : Option (Grid 12) := box27686_26_gram1729_rightRows.map Grid.ofRows
private theorem box27686_26_gram1729_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1729_run0 0 0 1 7 (-133162140048774) true = box27686_26_gram1729_right := by decide +kernel

private def box27686_26_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1729_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_26_gram1730_run0 : Option (Grid 12) := box27686_26_gram1730_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1730_run0_eq : (box27686_26_gram1729_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_26_gram1730_run0 := by decide +kernel

private theorem box27686_26_gram1730_run : box27686_26_gram1729_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_26_gram1730_run0 :=
  box27686_26_gram1730_run0_eq

def box27686_26_gram1730 : Tree 12 := .close 2 0x71a57531
private theorem box27686_26_gram1730_checked : box27686_26_gram1730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1729_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1730_run (by decide +kernel)

private def box27686_26_gram1731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1729_right.bind (run row27686Orientation.signs 25 0x5431984084a7879384939073807353719840974084a7849398a387a375a380a3a3414031a940a073a4715371437170517031))).map Grid.toRows)
private def box27686_26_gram1731_run0 : Option (Grid 12) := box27686_26_gram1731_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1731_run0_eq : (box27686_26_gram1729_right.bind (run row27686Orientation.signs 25 0x5431984084a7879384939073807353719840974084a7849398a387a375a380a3a3414031a940a073a4715371437170517031)) = box27686_26_gram1731_run0 := by decide +kernel

private theorem box27686_26_gram1731_run : box27686_26_gram1729_right.bind (run row27686Orientation.signs 25 0x5431984084a7879384939073807353719840974084a7849398a387a375a380a3a3414031a940a073a4715371437170517031) = box27686_26_gram1731_run0 :=
  box27686_26_gram1731_run0_eq

private def box27686_26_gram1731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1731_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram1731_left : Option (Grid 12) := box27686_26_gram1731_leftRows.map Grid.ofRows
private theorem box27686_26_gram1731_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1731_run0 0 0 1 10 (152183712950925) false = box27686_26_gram1731_left := by decide +kernel

private def box27686_26_gram1731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1731_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram1731_right : Option (Grid 12) := box27686_26_gram1731_rightRows.map Grid.ofRows
private theorem box27686_26_gram1731_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1731_run0 0 0 1 10 (152183712950925) true = box27686_26_gram1731_right := by decide +kernel

private def box27686_26_gram1732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1731_left.bind (run row27686Orientation.signs 13 0x879397409073974087a375a370a3a3414031435154a1a471a051))).map Grid.toRows)
private def box27686_26_gram1732_run0 : Option (Grid 12) := box27686_26_gram1732_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1732_run0_eq : (box27686_26_gram1731_left.bind (run row27686Orientation.signs 13 0x879397409073974087a375a370a3a3414031435154a1a471a051)) = box27686_26_gram1732_run0 := by decide +kernel

private theorem box27686_26_gram1732_run : box27686_26_gram1731_left.bind (run row27686Orientation.signs 13 0x879397409073974087a375a370a3a3414031435154a1a471a051) = box27686_26_gram1732_run0 :=
  box27686_26_gram1732_run0_eq

private def box27686_26_gram1732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1732_run0 0 0 3 7 (30564542366523) false).map Grid.toRows)
private def box27686_26_gram1732_left : Option (Grid 12) := box27686_26_gram1732_leftRows.map Grid.ofRows
private theorem box27686_26_gram1732_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1732_run0 0 0 3 7 (30564542366523) false = box27686_26_gram1732_left := by decide +kernel

private def box27686_26_gram1732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1732_run0 0 0 3 7 (30564542366523) true).map Grid.toRows)
private def box27686_26_gram1732_right : Option (Grid 12) := box27686_26_gram1732_rightRows.map Grid.ofRows
private theorem box27686_26_gram1732_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1732_run0 0 0 3 7 (30564542366523) true = box27686_26_gram1732_right := by decide +kernel

private def box27686_26_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1732_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7535371b3a9b7a88793ba83a983b783b573a341a490a940b3a9b39887a3a983b78398739073a3414031a940974087a3a073907343717031))).map Grid.toRows)
private def box27686_26_gram1733_run0 : Option (Grid 12) := box27686_26_gram1733_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1733_run0_eq : (box27686_26_gram1732_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7535371b3a9b7a88793ba83a983b783b573a341a490a940b3a9b39887a3a983b78398739073a3414031a940974087a3a073907343717031)) = box27686_26_gram1733_run0 := by decide +kernel

private def box27686_26_gram1733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1733_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_26_gram1733_run32 : Option (Grid 12) := box27686_26_gram1733_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1733_run32_eq : (box27686_26_gram1733_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_26_gram1733_run32 := by decide +kernel

private theorem box27686_26_gram1733_run : box27686_26_gram1732_left.bind (run row27686Orientation.signs 33 0x52b6b265b573b2735273b7535371b3a9b7a88793ba83a983b783b573a341a490a940b3a9b39887a3a983b78398739073a3414031a940974087a3a073907343717031) = box27686_26_gram1733_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b2735273b7535371b3a9b7a88793ba83a983b783b573a341a490a940b3a9b39887a3a983b78398739073a3414031a940974087a3a073907343717031 box27686_26_gram1733_run0_eq (box27686_26_gram1733_run32_eq)

def box27686_26_gram1733 : Tree 12 := .close 33 0x52b6b265b573b2735273b7535371b3a9b7a88793ba83a983b783b573a341a490a940b3a9b39887a3a983b78398739073a3414031a940974087a3a073907343717031
private theorem box27686_26_gram1733_checked : box27686_26_gram1733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1732_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1733_run (by decide +kernel)

private def box27686_26_gram1734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1732_right.bind (run row27686Orientation.signs 7 0x73a8a37575a38793987353717531))).map Grid.toRows)
private def box27686_26_gram1734_run0 : Option (Grid 12) := box27686_26_gram1734_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1734_run0_eq : (box27686_26_gram1732_right.bind (run row27686Orientation.signs 7 0x73a8a37575a38793987353717531)) = box27686_26_gram1734_run0 := by decide +kernel

private theorem box27686_26_gram1734_run : box27686_26_gram1732_right.bind (run row27686Orientation.signs 7 0x73a8a37575a38793987353717531) = box27686_26_gram1734_run0 :=
  box27686_26_gram1734_run0_eq

def box27686_26_gram1734 : Tree 12 := .close 7 0x73a8a37575a38793987353717531
private theorem box27686_26_gram1734_checked : box27686_26_gram1734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1732_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1734_run (by decide +kernel)

def box27686_26_gram1732 : Tree 12 := .split 13 0x879397409073974087a375a370a3a3414031435154a1a471a051 3 7 (30564542366523) box27686_26_gram1733 box27686_26_gram1734
private theorem box27686_26_gram1732_checked : box27686_26_gram1732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1731_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1732_run box27686_26_gram1732_left_eq box27686_26_gram1732_right_eq box27686_26_gram1733_checked box27686_26_gram1734_checked

private def box27686_26_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1731_right.bind (run row27686Orientation.signs 32 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a587938193ba83b78398739673b573a273827391732173907376536352735170314031a621632132a096709740b7a8b39891a561a5a675437587a375a38793ba83b78398739573a27352732173a0739073a653765363525371735154317031403132a0a94097406320b398437587a375a387939873a2735273a07390735471537173516051543170315031403132a09740437587a375a370a38793a273a0739073547153717351a341403132a0974061a5437575a370a3a273a07354a1a471a051a341))).map Grid.toRows)
private def box27686_26_gram1735_run0 : Option (Grid 12) := box27686_26_gram1735_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1735_run0_eq : (box27686_26_gram1731_right.bind (run row27686Orientation.signs 32 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a587938193ba83b78398739673b573a273827391732173907376536352735170314031a621632132a096709740b7a8b39891a561a5a675437587a375a38793ba83b78398739573a27352732173a0739073a653765363525371735154317031403132a0a94097406320b398437587a375a387939873a2735273a07390735471537173516051543170315031403132a09740437587a375a370a38793a273a0739073547153717351a341403132a0974061a5437575a370a3a273a07354a1a471a051a341)) = box27686_26_gram1735_run0 := by decide +kernel

private def box27686_26_gram1735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1735_run0.bind (run row27686Orientation.signs 32 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a587938193ba83b78398739673b573a273827391732173907376536352735170314031a621632132a096709740b7a8b39891a561a5a675437587a375a38793ba83b78398739573a27352732173a0739073a653765363525371735154317031403132a0a94097406320b398437587a375a387939873a2735273a0739073547153717351))).map Grid.toRows)
private def box27686_26_gram1735_run32 : Option (Grid 12) := box27686_26_gram1735_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1735_run32_eq : (box27686_26_gram1735_run0.bind (run row27686Orientation.signs 32 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a587938193ba83b78398739673b573a273827391732173907376536352735170314031a621632132a096709740b7a8b39891a561a5a675437587a375a38793ba83b78398739573a27352732173a0739073a653765363525371735154317031403132a0a94097406320b398437587a375a387939873a2735273a0739073547153717351)) = box27686_26_gram1735_run32 := by decide +kernel

private def box27686_26_gram1735_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1735_run32.bind (run row27686Orientation.signs 32 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a587938193ba83b78398739673b573a273827391732173907376536352735170314031a621632132a096709740b7a8b39891a561a5a675437587a375a38793ba83b783))).map Grid.toRows)
private def box27686_26_gram1735_run64 : Option (Grid 12) := box27686_26_gram1735_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1735_run64_eq : (box27686_26_gram1735_run32.bind (run row27686Orientation.signs 32 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a587938193ba83b78398739673b573a273827391732173907376536352735170314031a621632132a096709740b7a8b39891a561a5a675437587a375a38793ba83b783)) = box27686_26_gram1735_run64 := by decide +kernel

private def box27686_26_gram1735_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1735_run64.bind (run row27686Orientation.signs 32 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a58793))).map Grid.toRows)
private def box27686_26_gram1735_run96 : Option (Grid 12) := box27686_26_gram1735_run96Rows.map Grid.ofRows
private theorem box27686_26_gram1735_run96_eq : (box27686_26_gram1735_run64.bind (run row27686Orientation.signs 32 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a58793)) = box27686_26_gram1735_run96 := by decide +kernel

private theorem box27686_26_gram1735_run : box27686_26_gram1731_right.bind (run row27686Orientation.signs 128 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a587938193ba83b78398739673b573a273827391732173907376536352735170314031a621632132a096709740b7a8b39891a561a5a675437587a375a38793ba83b78398739573a27352732173a0739073a653765363525371735154317031403132a0a94097406320b398437587a375a387939873a2735273a07390735471537173516051543170315031403132a09740437587a375a370a38793a273a0739073547153717351a341403132a0974061a5437575a370a3a273a07354a1a471a051a341) = box27686_26_gram1735_run96 :=
  run_from_eq row27686Orientation.signs 32 96 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a587938193ba83b78398739673b573a273827391732173907376536352735170314031a621632132a096709740b7a8b39891a561a5a675437587a375a38793ba83b78398739573a27352732173a0739073a653765363525371735154317031403132a0a94097406320b398437587a375a387939873a2735273a07390735471537173516051543170315031403132a09740437587a375a370a38793a273a0739073547153717351a341403132a0974061a5437575a370a3a273a07354a1a471a051a341 box27686_26_gram1735_run0_eq (run_from_eq row27686Orientation.signs 32 64 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a587938193ba83b78398739673b573a273827391732173907376536352735170314031a621632132a096709740b7a8b39891a561a5a675437587a375a38793ba83b78398739573a27352732173a0739073a653765363525371735154317031403132a0a94097406320b398437587a375a387939873a2735273a0739073547153717351 box27686_26_gram1735_run32_eq (run_from_eq row27686Orientation.signs 32 32 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a587938193ba83b78398739673b573a273827391732173907376536352735170314031a621632132a096709740b7a8b39891a561a5a675437587a375a38793ba83b783 box27686_26_gram1735_run64_eq (box27686_26_gram1735_run96_eq)))

def box27686_26_gram1735 : Tree 12 := .close 128 0x9732926132619631632192a063a9a9b896b891a561a5ba6598739673b5739573a273927321739073a6218621632132a0a940974086b9b7a8b39895b661a587938193ba83b78398739673b573a273827391732173907376536352735170314031a621632132a096709740b7a8b39891a561a5a675437587a375a38793ba83b78398739573a27352732173a0739073a653765363525371735154317031403132a0a94097406320b398437587a375a387939873a2735273a07390735471537173516051543170315031403132a09740437587a375a370a38793a273a0739073547153717351a341403132a0974061a5437575a370a3a273a07354a1a471a051a341
private theorem box27686_26_gram1735_checked : box27686_26_gram1735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1731_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1735_run (by decide +kernel)

def box27686_26_gram1731 : Tree 12 := .split 25 0x5431984084a7879384939073807353719840974084a7849398a387a375a380a3a3414031a940a073a4715371437170517031 1 10 (152183712950925) box27686_26_gram1732 box27686_26_gram1735
private theorem box27686_26_gram1731_checked : box27686_26_gram1731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1729_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1731_run box27686_26_gram1731_left_eq box27686_26_gram1731_right_eq box27686_26_gram1732_checked box27686_26_gram1735_checked

def box27686_26_gram1729 : Tree 12 := .split 7 0x4031435150735471537175a37031 1 7 (-133162140048774) box27686_26_gram1730 box27686_26_gram1731
private theorem box27686_26_gram1729_checked : box27686_26_gram1729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1728_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1729_run box27686_26_gram1729_left_eq box27686_26_gram1729_right_eq box27686_26_gram1730_checked box27686_26_gram1731_checked

private def box27686_26_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1728_right.bind (run row27686Orientation.signs 6 0x31a773a571a5a37575a37531))).map Grid.toRows)
private def box27686_26_gram1736_run0 : Option (Grid 12) := box27686_26_gram1736_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1736_run0_eq : (box27686_26_gram1728_right.bind (run row27686Orientation.signs 6 0x31a773a571a5a37575a37531)) = box27686_26_gram1736_run0 := by decide +kernel

private theorem box27686_26_gram1736_run : box27686_26_gram1728_right.bind (run row27686Orientation.signs 6 0x31a773a571a5a37575a37531) = box27686_26_gram1736_run0 :=
  box27686_26_gram1736_run0_eq

def box27686_26_gram1736 : Tree 12 := .close 6 0x31a773a571a5a37575a37531
private theorem box27686_26_gram1736_checked : box27686_26_gram1736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1728_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1736_run (by decide +kernel)

def box27686_26_gram1728 : Tree 12 := .split 3 0xa34175a1a471 3 7 (41022002389729) box27686_26_gram1729 box27686_26_gram1736
private theorem box27686_26_gram1728_checked : box27686_26_gram1728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1720_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1728_run box27686_26_gram1728_left_eq box27686_26_gram1728_right_eq box27686_26_gram1729_checked box27686_26_gram1736_checked

def box27686_26_gram1720 : Tree 12 := .split 7 0x43519541a97454a1a47143719741 1 10 (140865401964689) box27686_26_gram1721 box27686_26_gram1728
private theorem box27686_26_gram1720_checked : box27686_26_gram1720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1718_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1720_run box27686_26_gram1720_left_eq box27686_26_gram1720_right_eq box27686_26_gram1721_checked box27686_26_gram1728_checked

def box27686_26_gram1718 : Tree 12 := .split 0 0x0 1 7 (-148529642903000) box27686_26_gram1719 box27686_26_gram1720
private theorem box27686_26_gram1718_checked : box27686_26_gram1718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1717_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1718_run box27686_26_gram1718_left_eq box27686_26_gram1718_right_eq box27686_26_gram1719_checked box27686_26_gram1720_checked

private def box27686_26_gram1737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1717_right.bind (run row27686Orientation.signs 6 0xa175713275a1327175317130))).map Grid.toRows)
private def box27686_26_gram1737_run0 : Option (Grid 12) := box27686_26_gram1737_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1737_run0_eq : (box27686_26_gram1717_right.bind (run row27686Orientation.signs 6 0xa175713275a1327175317130)) = box27686_26_gram1737_run0 := by decide +kernel

private theorem box27686_26_gram1737_run : box27686_26_gram1717_right.bind (run row27686Orientation.signs 6 0xa175713275a1327175317130) = box27686_26_gram1737_run0 :=
  box27686_26_gram1737_run0_eq

def box27686_26_gram1737 : Tree 12 := .close 6 0xa175713275a1327175317130
private theorem box27686_26_gram1737_checked : box27686_26_gram1737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1717_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1737_run (by decide +kernel)

def box27686_26_gram1717 : Tree 12 := .split 0 0x0 3 7 (63964727207250) box27686_26_gram1718 box27686_26_gram1737
private theorem box27686_26_gram1717_checked : box27686_26_gram1717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1716_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1717_run box27686_26_gram1717_left_eq box27686_26_gram1717_right_eq box27686_26_gram1718_checked box27686_26_gram1737_checked

private def box27686_26_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1716_right.bind (run row27686Orientation.signs 32 0xa5735371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a35175a371535371a35175a37153537175a37153735175a3735175a375a1a351))).map Grid.toRows)
private def box27686_26_gram1738_run0 : Option (Grid 12) := box27686_26_gram1738_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1738_run0_eq : (box27686_26_gram1716_right.bind (run row27686Orientation.signs 32 0xa5735371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a35175a371535371a35175a37153537175a37153735175a3735175a375a1a351)) = box27686_26_gram1738_run0 := by decide +kernel

private def box27686_26_gram1738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1738_run0.bind (run row27686Orientation.signs 2 0xa5735371))).map Grid.toRows)
private def box27686_26_gram1738_run32 : Option (Grid 12) := box27686_26_gram1738_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1738_run32_eq : (box27686_26_gram1738_run0.bind (run row27686Orientation.signs 2 0xa5735371)) = box27686_26_gram1738_run32 := by decide +kernel

private theorem box27686_26_gram1738_run : box27686_26_gram1716_right.bind (run row27686Orientation.signs 34 0xa5735371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a35175a371535371a35175a37153537175a37153735175a3735175a375a1a351) = box27686_26_gram1738_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa5735371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a35175a371535371a35175a37153537175a37153735175a3735175a375a1a351 box27686_26_gram1738_run0_eq (box27686_26_gram1738_run32_eq)

def box27686_26_gram1738 : Tree 12 := .close 34 0xa5735371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a35175a371535371a35175a37153537175a37153735175a3735175a375a1a351
private theorem box27686_26_gram1738_checked : box27686_26_gram1738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1716_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1738_run (by decide +kernel)

def box27686_26_gram1716 : Tree 12 := .split 11 0x73213210213032102130321021309174327170417531 1 10 (163502023937161) box27686_26_gram1717 box27686_26_gram1738
theorem box27686_26_gram1716_checked : box27686_26_gram1716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1715_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1716_run box27686_26_gram1716_left_eq box27686_26_gram1716_right_eq box27686_26_gram1717_checked box27686_26_gram1738_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
