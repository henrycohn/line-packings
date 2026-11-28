module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box11.Bounds

/-! # Gram checks for row 23791 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram5_right.bind (run row23791Orientation.signs 32 0x4251842154814381428182617182853281328561826180614251615260528132826121303210813254818261213032105021213032106152813280322130321021303210))).map Grid.toRows)
private def box23791_11_gram23_run0 : Option (Grid 12) := box23791_11_gram23_run0Rows.map Grid.ofRows
private theorem box23791_11_gram23_run0_eq : (box23791_11_gram5_right.bind (run row23791Orientation.signs 32 0x4251842154814381428182617182853281328561826180614251615260528132826121303210813254818261213032105021213032106152813280322130321021303210)) = box23791_11_gram23_run0 := by decide +kernel

private def box23791_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram23_run0.bind (run row23791Orientation.signs 2 0x42518421))).map Grid.toRows)
private def box23791_11_gram23_run32 : Option (Grid 12) := box23791_11_gram23_run32Rows.map Grid.ofRows
private theorem box23791_11_gram23_run32_eq : (box23791_11_gram23_run0.bind (run row23791Orientation.signs 2 0x42518421)) = box23791_11_gram23_run32 := by decide +kernel

private theorem box23791_11_gram23_run : box23791_11_gram5_right.bind (run row23791Orientation.signs 34 0x4251842154814381428182617182853281328561826180614251615260528132826121303210813254818261213032105021213032106152813280322130321021303210) = box23791_11_gram23_run32 :=
  run_from_eq row23791Orientation.signs 32 2 0x4251842154814381428182617182853281328561826180614251615260528132826121303210813254818261213032105021213032106152813280322130321021303210 box23791_11_gram23_run0_eq (box23791_11_gram23_run32_eq)

private def box23791_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram23_run32 0 0 0 7 (103199678194436) false).map Grid.toRows)
private def box23791_11_gram23_left : Option (Grid 12) := box23791_11_gram23_leftRows.map Grid.ofRows
private theorem box23791_11_gram23_left_eq : splitChild? row23791Orientation.signs box23791_11_gram23_run32 0 0 0 7 (103199678194436) false = box23791_11_gram23_left := by decide +kernel

private def box23791_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram23_run32 0 0 0 7 (103199678194436) true).map Grid.toRows)
private def box23791_11_gram23_right : Option (Grid 12) := box23791_11_gram23_rightRows.map Grid.ofRows
private theorem box23791_11_gram23_right_eq : splitChild? row23791Orientation.signs box23791_11_gram23_run32 0 0 0 7 (103199678194436) true = box23791_11_gram23_right := by decide +kernel

private def box23791_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram23_left.bind (run row23791Orientation.signs 2 0x76817120))).map Grid.toRows)
private def box23791_11_gram24_run0 : Option (Grid 12) := box23791_11_gram24_run0Rows.map Grid.ofRows
private theorem box23791_11_gram24_run0_eq : (box23791_11_gram23_left.bind (run row23791Orientation.signs 2 0x76817120)) = box23791_11_gram24_run0 := by decide +kernel

private theorem box23791_11_gram24_run : box23791_11_gram23_left.bind (run row23791Orientation.signs 2 0x76817120) = box23791_11_gram24_run0 :=
  box23791_11_gram24_run0_eq

private def box23791_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram24_run0 0 0 0 7 (92697542945324) false).map Grid.toRows)
private def box23791_11_gram24_left : Option (Grid 12) := box23791_11_gram24_leftRows.map Grid.ofRows
private theorem box23791_11_gram24_left_eq : splitChild? row23791Orientation.signs box23791_11_gram24_run0 0 0 0 7 (92697542945324) false = box23791_11_gram24_left := by decide +kernel

private def box23791_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram24_run0 0 0 0 7 (92697542945324) true).map Grid.toRows)
private def box23791_11_gram24_right : Option (Grid 12) := box23791_11_gram24_rightRows.map Grid.ofRows
private theorem box23791_11_gram24_right_eq : splitChild? row23791Orientation.signs box23791_11_gram24_run0 0 0 0 7 (92697542945324) true = box23791_11_gram24_right := by decide +kernel

private def box23791_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram24_left.bind (run row23791Orientation.signs 29 0x40a7a076a0617451a690a697a03154709760a376a176a076a072607275627681718076206310a697807260727681748097608720762073207120))).map Grid.toRows)
private def box23791_11_gram25_run0 : Option (Grid 12) := box23791_11_gram25_run0Rows.map Grid.ofRows
private theorem box23791_11_gram25_run0_eq : (box23791_11_gram24_left.bind (run row23791Orientation.signs 29 0x40a7a076a0617451a690a697a03154709760a376a176a076a072607275627681718076206310a697807260727681748097608720762073207120)) = box23791_11_gram25_run0 := by decide +kernel

private theorem box23791_11_gram25_run : box23791_11_gram24_left.bind (run row23791Orientation.signs 29 0x40a7a076a0617451a690a697a03154709760a376a176a076a072607275627681718076206310a697807260727681748097608720762073207120) = box23791_11_gram25_run0 :=
  box23791_11_gram25_run0_eq

def box23791_11_gram25 : Tree 12 := .close 29 0x40a7a076a0617451a690a697a03154709760a376a176a076a072607275627681718076206310a697807260727681748097608720762073207120
private theorem box23791_11_gram25_checked : box23791_11_gram25.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram25_run (by decide +kernel)

private def box23791_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram24_right.bind (run row23791Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23791_11_gram26_run0 : Option (Grid 12) := box23791_11_gram26_run0Rows.map Grid.ofRows
private theorem box23791_11_gram26_run0_eq : (box23791_11_gram24_right.bind (run row23791Orientation.signs 1 0x7620)) = box23791_11_gram26_run0 := by decide +kernel

private theorem box23791_11_gram26_run : box23791_11_gram24_right.bind (run row23791Orientation.signs 1 0x7620) = box23791_11_gram26_run0 :=
  box23791_11_gram26_run0_eq

private def box23791_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram26_run0 0 0 1 2 (95527422275460) false).map Grid.toRows)
private def box23791_11_gram26_left : Option (Grid 12) := box23791_11_gram26_leftRows.map Grid.ofRows
private theorem box23791_11_gram26_left_eq : splitChild? row23791Orientation.signs box23791_11_gram26_run0 0 0 1 2 (95527422275460) false = box23791_11_gram26_left := by decide +kernel

private def box23791_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram26_run0 0 0 1 2 (95527422275460) true).map Grid.toRows)
private def box23791_11_gram26_right : Option (Grid 12) := box23791_11_gram26_rightRows.map Grid.ofRows
private theorem box23791_11_gram26_right_eq : splitChild? row23791Orientation.signs box23791_11_gram26_run0 0 0 1 2 (95527422275460) true = box23791_11_gram26_right := by decide +kernel

private def box23791_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram26_left.bind (run row23791Orientation.signs 32 0xa6717621a69071a991a7a697a197a176a07690837182a07297627681a0718261806192317620a6979186986397536352615260527532813253215021732071203210))).map Grid.toRows)
private def box23791_11_gram27_run0 : Option (Grid 12) := box23791_11_gram27_run0Rows.map Grid.ofRows
private theorem box23791_11_gram27_run0_eq : (box23791_11_gram26_left.bind (run row23791Orientation.signs 32 0xa6717621a69071a991a7a697a197a176a07690837182a07297627681a0718261806192317620a6979186986397536352615260527532813253215021732071203210)) = box23791_11_gram27_run0 := by decide +kernel

private def box23791_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram27_run0.bind (run row23791Orientation.signs 1 0xa671))).map Grid.toRows)
private def box23791_11_gram27_run32 : Option (Grid 12) := box23791_11_gram27_run32Rows.map Grid.ofRows
private theorem box23791_11_gram27_run32_eq : (box23791_11_gram27_run0.bind (run row23791Orientation.signs 1 0xa671)) = box23791_11_gram27_run32 := by decide +kernel

private theorem box23791_11_gram27_run : box23791_11_gram26_left.bind (run row23791Orientation.signs 33 0xa6717621a69071a991a7a697a197a176a07690837182a07297627681a0718261806192317620a6979186986397536352615260527532813253215021732071203210) = box23791_11_gram27_run32 :=
  run_from_eq row23791Orientation.signs 32 1 0xa6717621a69071a991a7a697a197a176a07690837182a07297627681a0718261806192317620a6979186986397536352615260527532813253215021732071203210 box23791_11_gram27_run0_eq (box23791_11_gram27_run32_eq)

def box23791_11_gram27 : Tree 12 := .close 33 0xa6717621a69071a991a7a697a197a176a07690837182a07297627681a0718261806192317620a6979186986397536352615260527532813253215021732071203210
private theorem box23791_11_gram27_checked : box23791_11_gram27.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram27_run (by decide +kernel)

private def box23791_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram26_right.bind (run row23791Orientation.signs 32 0x91a79186a1769863a692718297626352615281327681826192312130762071203210a2979186928398639753635261526052753281327321532150212130732071203210))).map Grid.toRows)
private def box23791_11_gram28_run0 : Option (Grid 12) := box23791_11_gram28_run0Rows.map Grid.ofRows
private theorem box23791_11_gram28_run0_eq : (box23791_11_gram26_right.bind (run row23791Orientation.signs 32 0x91a79186a1769863a692718297626352615281327681826192312130762071203210a2979186928398639753635261526052753281327321532150212130732071203210)) = box23791_11_gram28_run0 := by decide +kernel

private def box23791_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram28_run0.bind (run row23791Orientation.signs 2 0x91a79186))).map Grid.toRows)
private def box23791_11_gram28_run32 : Option (Grid 12) := box23791_11_gram28_run32Rows.map Grid.ofRows
private theorem box23791_11_gram28_run32_eq : (box23791_11_gram28_run0.bind (run row23791Orientation.signs 2 0x91a79186)) = box23791_11_gram28_run32 := by decide +kernel

private theorem box23791_11_gram28_run : box23791_11_gram26_right.bind (run row23791Orientation.signs 34 0x91a79186a1769863a692718297626352615281327681826192312130762071203210a2979186928398639753635261526052753281327321532150212130732071203210) = box23791_11_gram28_run32 :=
  run_from_eq row23791Orientation.signs 32 2 0x91a79186a1769863a692718297626352615281327681826192312130762071203210a2979186928398639753635261526052753281327321532150212130732071203210 box23791_11_gram28_run0_eq (box23791_11_gram28_run32_eq)

def box23791_11_gram28 : Tree 12 := .close 34 0x91a79186a1769863a692718297626352615281327681826192312130762071203210a2979186928398639753635261526052753281327321532150212130732071203210
private theorem box23791_11_gram28_checked : box23791_11_gram28.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram28_run (by decide +kernel)

def box23791_11_gram26 : Tree 12 := .split 1 0x7620 1 2 (95527422275460) box23791_11_gram27 box23791_11_gram28
private theorem box23791_11_gram26_checked : box23791_11_gram26.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram26_run box23791_11_gram26_left_eq box23791_11_gram26_right_eq box23791_11_gram27_checked box23791_11_gram28_checked

def box23791_11_gram24 : Tree 12 := .split 2 0x76817120 0 7 (92697542945324) box23791_11_gram25 box23791_11_gram26
private theorem box23791_11_gram24_checked : box23791_11_gram24.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram24_run box23791_11_gram24_left_eq box23791_11_gram24_right_eq box23791_11_gram25_checked box23791_11_gram26_checked

private theorem box23791_11_gram29_run : box23791_11_gram23_right.bind (run row23791Orientation.signs 0 0x0) = box23791_11_gram23_right :=
  run_from_zero row23791Orientation.signs 0 box23791_11_gram23_right

private def box23791_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram23_right 0 0 0 7 (113701813443548) false).map Grid.toRows)
private def box23791_11_gram29_left : Option (Grid 12) := box23791_11_gram29_leftRows.map Grid.ofRows
private theorem box23791_11_gram29_left_eq : splitChild? row23791Orientation.signs box23791_11_gram23_right 0 0 0 7 (113701813443548) false = box23791_11_gram29_left := by decide +kernel

private def box23791_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram23_right 0 0 0 7 (113701813443548) true).map Grid.toRows)
private def box23791_11_gram29_right : Option (Grid 12) := box23791_11_gram29_rightRows.map Grid.ofRows
private theorem box23791_11_gram29_right_eq : splitChild? row23791Orientation.signs box23791_11_gram23_right 0 0 0 7 (113701813443548) true = box23791_11_gram29_right := by decide +kernel

private def box23791_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram29_left.bind (run row23791Orientation.signs 6 0x547075327432748087207320))).map Grid.toRows)
private def box23791_11_gram30_run0 : Option (Grid 12) := box23791_11_gram30_run0Rows.map Grid.ofRows
private theorem box23791_11_gram30_run0_eq : (box23791_11_gram29_left.bind (run row23791Orientation.signs 6 0x547075327432748087207320)) = box23791_11_gram30_run0 := by decide +kernel

private theorem box23791_11_gram30_run : box23791_11_gram29_left.bind (run row23791Orientation.signs 6 0x547075327432748087207320) = box23791_11_gram30_run0 :=
  box23791_11_gram30_run0_eq

private def box23791_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram30_run0 0 0 1 2 (95527422275460) false).map Grid.toRows)
private def box23791_11_gram30_left : Option (Grid 12) := box23791_11_gram30_leftRows.map Grid.ofRows
private theorem box23791_11_gram30_left_eq : splitChild? row23791Orientation.signs box23791_11_gram30_run0 0 0 1 2 (95527422275460) false = box23791_11_gram30_left := by decide +kernel

private def box23791_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram30_run0 0 0 1 2 (95527422275460) true).map Grid.toRows)
private def box23791_11_gram30_right : Option (Grid 12) := box23791_11_gram30_rightRows.map Grid.ofRows
private theorem box23791_11_gram30_right_eq : splitChild? row23791Orientation.signs box23791_11_gram30_run0 0 0 1 2 (95527422275460) true = box23791_11_gram30_right := by decide +kernel

private def box23791_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram30_left.bind (run row23791Orientation.signs 32 0x31a991a7a187a875a37571a4a893a59395627432a39185614251a54191a7a197a176a3754273a692a5729762a5419231a297a17654739753a692956291624371923143217620a2979186928398639753635261526052753281324281847182617451872173215321502171203210))).map Grid.toRows)
private def box23791_11_gram31_run0 : Option (Grid 12) := box23791_11_gram31_run0Rows.map Grid.ofRows
private theorem box23791_11_gram31_run0_eq : (box23791_11_gram30_left.bind (run row23791Orientation.signs 32 0x31a991a7a187a875a37571a4a893a59395627432a39185614251a54191a7a197a176a3754273a692a5729762a5419231a297a17654739753a692956291624371923143217620a2979186928398639753635261526052753281324281847182617451872173215321502171203210)) = box23791_11_gram31_run0 := by decide +kernel

private def box23791_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram31_run0.bind (run row23791Orientation.signs 23 0x31a991a7a187a875a37571a4a893a59395627432a39185614251a54191a7a197a176a3754273a692a5729762a541))).map Grid.toRows)
private def box23791_11_gram31_run32 : Option (Grid 12) := box23791_11_gram31_run32Rows.map Grid.ofRows
private theorem box23791_11_gram31_run32_eq : (box23791_11_gram31_run0.bind (run row23791Orientation.signs 23 0x31a991a7a187a875a37571a4a893a59395627432a39185614251a54191a7a197a176a3754273a692a5729762a541)) = box23791_11_gram31_run32 := by decide +kernel

private theorem box23791_11_gram31_run : box23791_11_gram30_left.bind (run row23791Orientation.signs 55 0x31a991a7a187a875a37571a4a893a59395627432a39185614251a54191a7a197a176a3754273a692a5729762a5419231a297a17654739753a692956291624371923143217620a2979186928398639753635261526052753281324281847182617451872173215321502171203210) = box23791_11_gram31_run32 :=
  run_from_eq row23791Orientation.signs 32 23 0x31a991a7a187a875a37571a4a893a59395627432a39185614251a54191a7a197a176a3754273a692a5729762a5419231a297a17654739753a692956291624371923143217620a2979186928398639753635261526052753281324281847182617451872173215321502171203210 box23791_11_gram31_run0_eq (box23791_11_gram31_run32_eq)

def box23791_11_gram31 : Tree 12 := .close 55 0x31a991a7a187a875a37571a4a893a59395627432a39185614251a54191a7a197a176a3754273a692a5729762a5419231a297a17654739753a692956291624371923143217620a2979186928398639753635261526052753281324281847182617451872173215321502171203210
private theorem box23791_11_gram31_checked : box23791_11_gram31.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram31_run (by decide +kernel)

private def box23791_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram30_right.bind (run row23791Orientation.signs 32 0xa671a64176216421a690649021307120321071a991a7a176a076a692a0729762a071425192315490213076207120321094a7a2979586918692839083986397536352615260528532753281326481826174517321532180215021213071203210))).map Grid.toRows)
private def box23791_11_gram32_run0 : Option (Grid 12) := box23791_11_gram32_run0Rows.map Grid.ofRows
private theorem box23791_11_gram32_run0_eq : (box23791_11_gram30_right.bind (run row23791Orientation.signs 32 0xa671a64176216421a690649021307120321071a991a7a176a076a692a0729762a071425192315490213076207120321094a7a2979586918692839083986397536352615260528532753281326481826174517321532180215021213071203210)) = box23791_11_gram32_run0 := by decide +kernel

private def box23791_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram32_run0.bind (run row23791Orientation.signs 16 0xa671a64176216421a690649021307120321071a991a7a176a076a692a0729762))).map Grid.toRows)
private def box23791_11_gram32_run32 : Option (Grid 12) := box23791_11_gram32_run32Rows.map Grid.ofRows
private theorem box23791_11_gram32_run32_eq : (box23791_11_gram32_run0.bind (run row23791Orientation.signs 16 0xa671a64176216421a690649021307120321071a991a7a176a076a692a0729762)) = box23791_11_gram32_run32 := by decide +kernel

private theorem box23791_11_gram32_run : box23791_11_gram30_right.bind (run row23791Orientation.signs 48 0xa671a64176216421a690649021307120321071a991a7a176a076a692a0729762a071425192315490213076207120321094a7a2979586918692839083986397536352615260528532753281326481826174517321532180215021213071203210) = box23791_11_gram32_run32 :=
  run_from_eq row23791Orientation.signs 32 16 0xa671a64176216421a690649021307120321071a991a7a176a076a692a0729762a071425192315490213076207120321094a7a2979586918692839083986397536352615260528532753281326481826174517321532180215021213071203210 box23791_11_gram32_run0_eq (box23791_11_gram32_run32_eq)

def box23791_11_gram32 : Tree 12 := .close 48 0xa671a64176216421a690649021307120321071a991a7a176a076a692a0729762a071425192315490213076207120321094a7a2979586918692839083986397536352615260528532753281326481826174517321532180215021213071203210
private theorem box23791_11_gram32_checked : box23791_11_gram32.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram32_run (by decide +kernel)

def box23791_11_gram30 : Tree 12 := .split 6 0x547075327432748087207320 1 2 (95527422275460) box23791_11_gram31 box23791_11_gram32
private theorem box23791_11_gram30_checked : box23791_11_gram30.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram30_run box23791_11_gram30_left_eq box23791_11_gram30_right_eq box23791_11_gram31_checked box23791_11_gram32_checked

private def box23791_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram29_right.bind (run row23791Orientation.signs 5 0x75327432732173207120))).map Grid.toRows)
private def box23791_11_gram33_run0 : Option (Grid 12) := box23791_11_gram33_run0Rows.map Grid.ofRows
private theorem box23791_11_gram33_run0_eq : (box23791_11_gram29_right.bind (run row23791Orientation.signs 5 0x75327432732173207120)) = box23791_11_gram33_run0 := by decide +kernel

private theorem box23791_11_gram33_run : box23791_11_gram29_right.bind (run row23791Orientation.signs 5 0x75327432732173207120) = box23791_11_gram33_run0 :=
  box23791_11_gram33_run0_eq

private def box23791_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram33_run0 0 0 1 2 (95527422275460) false).map Grid.toRows)
private def box23791_11_gram33_left : Option (Grid 12) := box23791_11_gram33_leftRows.map Grid.ofRows
private theorem box23791_11_gram33_left_eq : splitChild? row23791Orientation.signs box23791_11_gram33_run0 0 0 1 2 (95527422275460) false = box23791_11_gram33_left := by decide +kernel

private def box23791_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram33_run0 0 0 1 2 (95527422275460) true).map Grid.toRows)
private def box23791_11_gram33_right : Option (Grid 12) := box23791_11_gram33_rightRows.map Grid.ofRows
private theorem box23791_11_gram33_right_eq : splitChild? row23791Orientation.signs box23791_11_gram33_run0 0 0 1 2 (95527422275460) true = box23791_11_gram33_right := by decide +kernel

private def box23791_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram33_left.bind (run row23791Orientation.signs 32 0x42b3b27343b2b382b342b2814281437174517321731071b4b164b273427384b2b382b1828132b68142516421649094a7b16490835473b2739753b382b1829562b68143718261806174514251405192316421432142609186b1849283b273b382813254818471647182617451425184216490762094a7b287986397536352615260528732853275328132648154818471826174514251872173215321502171203210))).map Grid.toRows)
private def box23791_11_gram34_run0 : Option (Grid 12) := box23791_11_gram34_run0Rows.map Grid.ofRows
private theorem box23791_11_gram34_run0_eq : (box23791_11_gram33_left.bind (run row23791Orientation.signs 32 0x42b3b27343b2b382b342b2814281437174517321731071b4b164b273427384b2b382b1828132b68142516421649094a7b16490835473b2739753b382b1829562b68143718261806174514251405192316421432142609186b1849283b273b382813254818471647182617451425184216490762094a7b287986397536352615260528732853275328132648154818471826174514251872173215321502171203210)) = box23791_11_gram34_run0 := by decide +kernel

private def box23791_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram34_run0.bind (run row23791Orientation.signs 32 0x42b3b27343b2b382b342b2814281437174517321731071b4b164b273427384b2b382b1828132b68142516421649094a7b16490835473b2739753b382b1829562b68143718261806174514251405192316421432142609186b1849283b273b3828132))).map Grid.toRows)
private def box23791_11_gram34_run32 : Option (Grid 12) := box23791_11_gram34_run32Rows.map Grid.ofRows
private theorem box23791_11_gram34_run32_eq : (box23791_11_gram34_run0.bind (run row23791Orientation.signs 32 0x42b3b27343b2b382b342b2814281437174517321731071b4b164b273427384b2b382b1828132b68142516421649094a7b16490835473b2739753b382b1829562b68143718261806174514251405192316421432142609186b1849283b273b3828132)) = box23791_11_gram34_run32 := by decide +kernel

private def box23791_11_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram34_run32.bind (run row23791Orientation.signs 17 0x42b3b27343b2b382b342b2814281437174517321731071b4b164b273427384b2b382))).map Grid.toRows)
private def box23791_11_gram34_run64 : Option (Grid 12) := box23791_11_gram34_run64Rows.map Grid.ofRows
private theorem box23791_11_gram34_run64_eq : (box23791_11_gram34_run32.bind (run row23791Orientation.signs 17 0x42b3b27343b2b382b342b2814281437174517321731071b4b164b273427384b2b382)) = box23791_11_gram34_run64 := by decide +kernel

private theorem box23791_11_gram34_run : box23791_11_gram33_left.bind (run row23791Orientation.signs 81 0x42b3b27343b2b382b342b2814281437174517321731071b4b164b273427384b2b382b1828132b68142516421649094a7b16490835473b2739753b382b1829562b68143718261806174514251405192316421432142609186b1849283b273b382813254818471647182617451425184216490762094a7b287986397536352615260528732853275328132648154818471826174514251872173215321502171203210) = box23791_11_gram34_run64 :=
  run_from_eq row23791Orientation.signs 32 49 0x42b3b27343b2b382b342b2814281437174517321731071b4b164b273427384b2b382b1828132b68142516421649094a7b16490835473b2739753b382b1829562b68143718261806174514251405192316421432142609186b1849283b273b382813254818471647182617451425184216490762094a7b287986397536352615260528732853275328132648154818471826174514251872173215321502171203210 box23791_11_gram34_run0_eq (run_from_eq row23791Orientation.signs 32 17 0x42b3b27343b2b382b342b2814281437174517321731071b4b164b273427384b2b382b1828132b68142516421649094a7b16490835473b2739753b382b1829562b68143718261806174514251405192316421432142609186b1849283b273b3828132 box23791_11_gram34_run32_eq (box23791_11_gram34_run64_eq))

def box23791_11_gram34 : Tree 12 := .close 81 0x42b3b27343b2b382b342b2814281437174517321731071b4b164b273427384b2b382b1828132b68142516421649094a7b16490835473b2739753b382b1829562b68143718261806174514251405192316421432142609186b1849283b273b382813254818471647182617451425184216490762094a7b287986397536352615260528732853275328132648154818471826174514251872173215321502171203210
private theorem box23791_11_gram34_checked : box23791_11_gram34.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram34_run (by decide +kernel)

private def box23791_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram33_right.bind (run row23791Orientation.signs 32 0x42a3a273a372a3626352a6714251a241732153214321a6904270213076207120321074a994a7a297a176a0769083427397539453a692a072956261526052753254714371a071546180617451425140519231732153214321502164905490213076207120321094a7a297958691869283908398639753635261526052853275328132803264814281847182617451425187217321532180215021213071203210))).map Grid.toRows)
private def box23791_11_gram35_run0 : Option (Grid 12) := box23791_11_gram35_run0Rows.map Grid.ofRows
private theorem box23791_11_gram35_run0_eq : (box23791_11_gram33_right.bind (run row23791Orientation.signs 32 0x42a3a273a372a3626352a6714251a241732153214321a6904270213076207120321074a994a7a297a176a0769083427397539453a692a072956261526052753254714371a071546180617451425140519231732153214321502164905490213076207120321094a7a297958691869283908398639753635261526052853275328132803264814281847182617451425187217321532180215021213071203210)) = box23791_11_gram35_run0 := by decide +kernel

private def box23791_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram35_run0.bind (run row23791Orientation.signs 32 0x42a3a273a372a3626352a6714251a241732153214321a6904270213076207120321074a994a7a297a176a0769083427397539453a692a072956261526052753254714371a0715461806174514251405192317321532143215021649054902130))).map Grid.toRows)
private def box23791_11_gram35_run32 : Option (Grid 12) := box23791_11_gram35_run32Rows.map Grid.ofRows
private theorem box23791_11_gram35_run32_eq : (box23791_11_gram35_run0.bind (run row23791Orientation.signs 32 0x42a3a273a372a3626352a6714251a241732153214321a6904270213076207120321074a994a7a297a176a0769083427397539453a692a072956261526052753254714371a0715461806174514251405192317321532143215021649054902130)) = box23791_11_gram35_run32 := by decide +kernel

private def box23791_11_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram35_run32.bind (run row23791Orientation.signs 16 0x42a3a273a372a3626352a6714251a241732153214321a6904270213076207120))).map Grid.toRows)
private def box23791_11_gram35_run64 : Option (Grid 12) := box23791_11_gram35_run64Rows.map Grid.ofRows
private theorem box23791_11_gram35_run64_eq : (box23791_11_gram35_run32.bind (run row23791Orientation.signs 16 0x42a3a273a372a3626352a6714251a241732153214321a6904270213076207120)) = box23791_11_gram35_run64 := by decide +kernel

private theorem box23791_11_gram35_run : box23791_11_gram33_right.bind (run row23791Orientation.signs 80 0x42a3a273a372a3626352a6714251a241732153214321a6904270213076207120321074a994a7a297a176a0769083427397539453a692a072956261526052753254714371a071546180617451425140519231732153214321502164905490213076207120321094a7a297958691869283908398639753635261526052853275328132803264814281847182617451425187217321532180215021213071203210) = box23791_11_gram35_run64 :=
  run_from_eq row23791Orientation.signs 32 48 0x42a3a273a372a3626352a6714251a241732153214321a6904270213076207120321074a994a7a297a176a0769083427397539453a692a072956261526052753254714371a071546180617451425140519231732153214321502164905490213076207120321094a7a297958691869283908398639753635261526052853275328132803264814281847182617451425187217321532180215021213071203210 box23791_11_gram35_run0_eq (run_from_eq row23791Orientation.signs 32 16 0x42a3a273a372a3626352a6714251a241732153214321a6904270213076207120321074a994a7a297a176a0769083427397539453a692a072956261526052753254714371a0715461806174514251405192317321532143215021649054902130 box23791_11_gram35_run32_eq (box23791_11_gram35_run64_eq))

def box23791_11_gram35 : Tree 12 := .close 80 0x42a3a273a372a3626352a6714251a241732153214321a6904270213076207120321074a994a7a297a176a0769083427397539453a692a072956261526052753254714371a071546180617451425140519231732153214321502164905490213076207120321094a7a297958691869283908398639753635261526052853275328132803264814281847182617451425187217321532180215021213071203210
private theorem box23791_11_gram35_checked : box23791_11_gram35.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram35_run (by decide +kernel)

def box23791_11_gram33 : Tree 12 := .split 5 0x75327432732173207120 1 2 (95527422275460) box23791_11_gram34 box23791_11_gram35
private theorem box23791_11_gram33_checked : box23791_11_gram33.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram33_run box23791_11_gram33_left_eq box23791_11_gram33_right_eq box23791_11_gram34_checked box23791_11_gram35_checked

def box23791_11_gram29 : Tree 12 := .split 0 0x0 0 7 (113701813443548) box23791_11_gram30 box23791_11_gram33
private theorem box23791_11_gram29_checked : box23791_11_gram29.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram29_run box23791_11_gram29_left_eq box23791_11_gram29_right_eq box23791_11_gram30_checked box23791_11_gram33_checked

def box23791_11_gram23 : Tree 12 := .split 34 0x4251842154814381428182617182853281328561826180614251615260528132826121303210813254818261213032105021213032106152813280322130321021303210 0 7 (103199678194436) box23791_11_gram24 box23791_11_gram29
theorem box23791_11_gram23_checked : box23791_11_gram23.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram23_run box23791_11_gram23_left_eq box23791_11_gram23_right_eq box23791_11_gram24_checked box23791_11_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
