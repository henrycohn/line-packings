module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram583_left.bind (run row27686Orientation.signs 6 0x615253715273a95387a175a1))).map Grid.toRows)
private def box27686_20_gram584_run0 : Option (Grid 12) := box27686_20_gram584_run0Rows.map Grid.ofRows
private theorem box27686_20_gram584_run0_eq : (box27686_20_gram583_left.bind (run row27686Orientation.signs 6 0x615253715273a95387a175a1)) = box27686_20_gram584_run0 := by decide +kernel

private theorem box27686_20_gram584_run : box27686_20_gram583_left.bind (run row27686Orientation.signs 6 0x615253715273a95387a175a1) = box27686_20_gram584_run0 :=
  box27686_20_gram584_run0_eq

private def box27686_20_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram584_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram584_left : Option (Grid 12) := box27686_20_gram584_leftRows.map Grid.ofRows
private theorem box27686_20_gram584_left_eq : splitChild? row27686Orientation.signs box27686_20_gram584_run0 0 0 3 7 (5707186192698) false = box27686_20_gram584_left := by decide +kernel

private def box27686_20_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram584_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram584_right : Option (Grid 12) := box27686_20_gram584_rightRows.map Grid.ofRows
private theorem box27686_20_gram584_right_eq : splitChild? row27686Orientation.signs box27686_20_gram584_run0 0 0 3 7 (5707186192698) true = box27686_20_gram584_right := by decide +kernel

private def box27686_20_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram584_left.bind (run row27686Orientation.signs 18 0x2130321061a521737032a621321061a5a62121303210a27321732130321021737653a371))).map Grid.toRows)
private def box27686_20_gram585_run0 : Option (Grid 12) := box27686_20_gram585_run0Rows.map Grid.ofRows
private theorem box27686_20_gram585_run0_eq : (box27686_20_gram584_left.bind (run row27686Orientation.signs 18 0x2130321061a521737032a621321061a5a62121303210a27321732130321021737653a371)) = box27686_20_gram585_run0 := by decide +kernel

private theorem box27686_20_gram585_run : box27686_20_gram584_left.bind (run row27686Orientation.signs 18 0x2130321061a521737032a621321061a5a62121303210a27321732130321021737653a371) = box27686_20_gram585_run0 :=
  box27686_20_gram585_run0_eq

private def box27686_20_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram585_run0 0 0 1 7 (-59048429722669) false).map Grid.toRows)
private def box27686_20_gram585_left : Option (Grid 12) := box27686_20_gram585_leftRows.map Grid.ofRows
private theorem box27686_20_gram585_left_eq : splitChild? row27686Orientation.signs box27686_20_gram585_run0 0 0 1 7 (-59048429722669) false = box27686_20_gram585_left := by decide +kernel

private def box27686_20_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram585_run0 0 0 1 7 (-59048429722669) true).map Grid.toRows)
private def box27686_20_gram585_right : Option (Grid 12) := box27686_20_gram585_rightRows.map Grid.ofRows
private theorem box27686_20_gram585_right_eq : splitChild? row27686Orientation.signs box27686_20_gram585_run0 0 0 1 7 (-59048429722669) true = box27686_20_gram585_right := by decide +kernel

private def box27686_20_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram585_left.bind (run row27686Orientation.signs 24 0x763250316321a94061a58573827353714031a62187a375a3a273a0739143637275a1a471a37143717031762121303210))).map Grid.toRows)
private def box27686_20_gram586_run0 : Option (Grid 12) := box27686_20_gram586_run0Rows.map Grid.ofRows
private theorem box27686_20_gram586_run0_eq : (box27686_20_gram585_left.bind (run row27686Orientation.signs 24 0x763250316321a94061a58573827353714031a62187a375a3a273a0739143637275a1a471a37143717031762121303210)) = box27686_20_gram586_run0 := by decide +kernel

private theorem box27686_20_gram586_run : box27686_20_gram585_left.bind (run row27686Orientation.signs 24 0x763250316321a94061a58573827353714031a62187a375a3a273a0739143637275a1a471a37143717031762121303210) = box27686_20_gram586_run0 :=
  box27686_20_gram586_run0_eq

private def box27686_20_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram586_run0 0 0 1 10 (123638568079815) false).map Grid.toRows)
private def box27686_20_gram586_left : Option (Grid 12) := box27686_20_gram586_leftRows.map Grid.ofRows
private theorem box27686_20_gram586_left_eq : splitChild? row27686Orientation.signs box27686_20_gram586_run0 0 0 1 10 (123638568079815) false = box27686_20_gram586_left := by decide +kernel

private def box27686_20_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram586_run0 0 0 1 10 (123638568079815) true).map Grid.toRows)
private def box27686_20_gram586_right : Option (Grid 12) := box27686_20_gram586_rightRows.map Grid.ofRows
private theorem box27686_20_gram586_right_eq : splitChild? row27686Orientation.signs box27686_20_gram586_run0 0 0 1 10 (123638568079815) true = box27686_20_gram586_right := by decide +kernel

private def box27686_20_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram586_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a9836352967153719731a6218621a9409840914084a761a587a382a390a380a38493a983827352739853954387a175a154a1a471a371a621a021))).map Grid.toRows)
private def box27686_20_gram587_run0 : Option (Grid 12) := box27686_20_gram587_run0Rows.map Grid.ofRows
private theorem box27686_20_gram587_run0_eq : (box27686_20_gram586_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a9836352967153719731a6218621a9409840914084a761a587a382a390a380a38493a983827352739853954387a175a154a1a471a371a621a021)) = box27686_20_gram587_run0 := by decide +kernel

private def box27686_20_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram587_run0.bind (run row27686Orientation.signs 2 0x63a996b8))).map Grid.toRows)
private def box27686_20_gram587_run32 : Option (Grid 12) := box27686_20_gram587_run32Rows.map Grid.ofRows
private theorem box27686_20_gram587_run32_eq : (box27686_20_gram587_run0.bind (run row27686Orientation.signs 2 0x63a996b8)) = box27686_20_gram587_run32 := by decide +kernel

private theorem box27686_20_gram587_run : box27686_20_gram586_left.bind (run row27686Orientation.signs 34 0x63a996b863b8b39898b6a9836352967153719731a6218621a9409840914084a761a587a382a390a380a38493a983827352739853954387a175a154a1a471a371a621a021) = box27686_20_gram587_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63a996b863b8b39898b6a9836352967153719731a6218621a9409840914084a761a587a382a390a380a38493a983827352739853954387a175a154a1a471a371a621a021 box27686_20_gram587_run0_eq (box27686_20_gram587_run32_eq)

def box27686_20_gram587 : Tree 12 := .close 34 0x63a996b863b8b39898b6a9836352967153719731a6218621a9409840914084a761a587a382a390a380a38493a983827352739853954387a175a154a1a471a371a621a021
private theorem box27686_20_gram587_checked : box27686_20_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram586_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram587_run (by decide +kernel)

private def box27686_20_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram586_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a98396526352a6218621a9409840954086b998b661a592a390a38493a983827352738173807395629671847154715371a0519731a6218621a9409840914084a761a587a375a392a390a380a38493a983a2735273a073807350739853954387a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_20_gram588_run0 : Option (Grid 12) := box27686_20_gram588_run0Rows.map Grid.ofRows
private theorem box27686_20_gram588_run0_eq : (box27686_20_gram586_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a98396526352a6218621a9409840954086b998b661a592a390a38493a983827352738173807395629671847154715371a0519731a6218621a9409840914084a761a587a375a392a390a380a38493a983a2735273a073807350739853954387a175a154a182a1a471a371a621)) = box27686_20_gram588_run0 := by decide +kernel

private def box27686_20_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram588_run0.bind (run row27686Orientation.signs 27 0x63a996b863b8b39898b6a98396526352a6218621a9409840954086b998b661a592a390a38493a9838273527381738073956296718471))).map Grid.toRows)
private def box27686_20_gram588_run32 : Option (Grid 12) := box27686_20_gram588_run32Rows.map Grid.ofRows
private theorem box27686_20_gram588_run32_eq : (box27686_20_gram588_run0.bind (run row27686Orientation.signs 27 0x63a996b863b8b39898b6a98396526352a6218621a9409840954086b998b661a592a390a38493a9838273527381738073956296718471)) = box27686_20_gram588_run32 := by decide +kernel

private theorem box27686_20_gram588_run : box27686_20_gram586_right.bind (run row27686Orientation.signs 59 0x63a996b863b8b39898b6a98396526352a6218621a9409840954086b998b661a592a390a38493a983827352738173807395629671847154715371a0519731a6218621a9409840914084a761a587a375a392a390a380a38493a983a2735273a073807350739853954387a175a154a182a1a471a371a621) = box27686_20_gram588_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63a996b863b8b39898b6a98396526352a6218621a9409840954086b998b661a592a390a38493a983827352738173807395629671847154715371a0519731a6218621a9409840914084a761a587a375a392a390a380a38493a983a2735273a073807350739853954387a175a154a182a1a471a371a621 box27686_20_gram588_run0_eq (box27686_20_gram588_run32_eq)

def box27686_20_gram588 : Tree 12 := .close 59 0x63a996b863b8b39898b6a98396526352a6218621a9409840954086b998b661a592a390a38493a983827352738173807395629671847154715371a0519731a6218621a9409840914084a761a587a375a392a390a380a38493a983a2735273a073807350739853954387a175a154a182a1a471a371a621
private theorem box27686_20_gram588_checked : box27686_20_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram586_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram588_run (by decide +kernel)

def box27686_20_gram586 : Tree 12 := .split 24 0x763250316321a94061a58573827353714031a62187a375a3a273a0739143637275a1a471a37143717031762121303210 1 10 (123638568079815) box27686_20_gram587 box27686_20_gram588
private theorem box27686_20_gram586_checked : box27686_20_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram585_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram586_run box27686_20_gram586_left_eq box27686_20_gram586_right_eq box27686_20_gram587_checked box27686_20_gram588_checked

private def box27686_20_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram585_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862163219840964086b998b661a590a384936493a983a6218621a940984021309610321098b661a590a38493a2738273217380739853954363726072843270326471547153714271a621862176216321a0216021a94021309610321061a5647575a38573a2738273217360727632643242314031a6217621632121303210617587a3a2732173a073914387a175a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_20_gram589_run0 : Option (Grid 12) := box27686_20_gram589_run0Rows.map Grid.ofRows
private theorem box27686_20_gram589_run0_eq : (box27686_20_gram585_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862163219840964086b998b661a590a384936493a983a6218621a940984021309610321098b661a590a38493a2738273217380739853954363726072843270326471547153714271a621862176216321a0216021a94021309610321061a5647575a38573a2738273217360727632643242314031a6217621632121303210617587a3a2732173a073914387a175a1a4715471a3715371437170317621)) = box27686_20_gram589_run0 := by decide +kernel

private def box27686_20_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram589_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862163219840964086b998b661a590a384936493a983a6218621a940984021309610321098b661a590a38493a2738273217380739853954363726072843270326471547153714271a621862176216321a0216021a940213096103210))).map Grid.toRows)
private def box27686_20_gram589_run32 : Option (Grid 12) := box27686_20_gram589_run32Rows.map Grid.ofRows
private theorem box27686_20_gram589_run32_eq : (box27686_20_gram589_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862163219840964086b998b661a590a384936493a983a6218621a940984021309610321098b661a590a38493a2738273217380739853954363726072843270326471547153714271a621862176216321a0216021a940213096103210)) = box27686_20_gram589_run32 := by decide +kernel

private def box27686_20_gram589_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram589_run32.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6862163219840964086b998b661a590a384936493a983a6218621a940))).map Grid.toRows)
private def box27686_20_gram589_run64 : Option (Grid 12) := box27686_20_gram589_run64Rows.map Grid.ofRows
private theorem box27686_20_gram589_run64_eq : (box27686_20_gram589_run32.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6862163219840964086b998b661a590a384936493a983a6218621a940)) = box27686_20_gram589_run64 := by decide +kernel

private theorem box27686_20_gram589_run : box27686_20_gram585_right.bind (run row27686Orientation.signs 82 0x63b996b8b39898b6862163219840964086b998b661a590a384936493a983a6218621a940984021309610321098b661a590a38493a2738273217380739853954363726072843270326471547153714271a621862176216321a0216021a94021309610321061a5647575a38573a2738273217360727632643242314031a6217621632121303210617587a3a2732173a073914387a175a1a4715471a3715371437170317621) = box27686_20_gram589_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x63b996b8b39898b6862163219840964086b998b661a590a384936493a983a6218621a940984021309610321098b661a590a38493a2738273217380739853954363726072843270326471547153714271a621862176216321a0216021a94021309610321061a5647575a38573a2738273217360727632643242314031a6217621632121303210617587a3a2732173a073914387a175a1a4715471a3715371437170317621 box27686_20_gram589_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b6862163219840964086b998b661a590a384936493a983a6218621a940984021309610321098b661a590a38493a2738273217380739853954363726072843270326471547153714271a621862176216321a0216021a940213096103210 box27686_20_gram589_run32_eq (box27686_20_gram589_run64_eq))

def box27686_20_gram589 : Tree 12 := .close 82 0x63b996b8b39898b6862163219840964086b998b661a590a384936493a983a6218621a940984021309610321098b661a590a38493a2738273217380739853954363726072843270326471547153714271a621862176216321a0216021a94021309610321061a5647575a38573a2738273217360727632643242314031a6217621632121303210617587a3a2732173a073914387a175a1a4715471a3715371437170317621
private theorem box27686_20_gram589_checked : box27686_20_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram585_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram589_run (by decide +kernel)

def box27686_20_gram585 : Tree 12 := .split 18 0x2130321061a521737032a621321061a5a62121303210a27321732130321021737653a371 1 7 (-59048429722669) box27686_20_gram586 box27686_20_gram589
private theorem box27686_20_gram585_checked : box27686_20_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram584_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram585_run box27686_20_gram585_left_eq box27686_20_gram585_right_eq box27686_20_gram586_checked box27686_20_gram589_checked

private def box27686_20_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram584_right.bind (run row27686Orientation.signs 25 0x61a5a6212130321061a52173a6212130321061a5a273a6212130321061a5217376536352a62121303210a27352732173a371))).map Grid.toRows)
private def box27686_20_gram590_run0 : Option (Grid 12) := box27686_20_gram590_run0Rows.map Grid.ofRows
private theorem box27686_20_gram590_run0_eq : (box27686_20_gram584_right.bind (run row27686Orientation.signs 25 0x61a5a6212130321061a52173a6212130321061a5a273a6212130321061a5217376536352a62121303210a27352732173a371)) = box27686_20_gram590_run0 := by decide +kernel

private theorem box27686_20_gram590_run : box27686_20_gram584_right.bind (run row27686Orientation.signs 25 0x61a5a6212130321061a52173a6212130321061a5a273a6212130321061a5217376536352a62121303210a27352732173a371) = box27686_20_gram590_run0 :=
  box27686_20_gram590_run0_eq

private def box27686_20_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram590_run0 0 0 1 7 (-59048429722669) false).map Grid.toRows)
private def box27686_20_gram590_left : Option (Grid 12) := box27686_20_gram590_leftRows.map Grid.ofRows
private theorem box27686_20_gram590_left_eq : splitChild? row27686Orientation.signs box27686_20_gram590_run0 0 0 1 7 (-59048429722669) false = box27686_20_gram590_left := by decide +kernel

private def box27686_20_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram590_run0 0 0 1 7 (-59048429722669) true).map Grid.toRows)
private def box27686_20_gram590_right : Option (Grid 12) := box27686_20_gram590_rightRows.map Grid.ofRows
private theorem box27686_20_gram590_right_eq : splitChild? row27686Orientation.signs box27686_20_gram590_run0 0 0 1 7 (-59048429722669) true = box27686_20_gram590_right := by decide +kernel

private def box27686_20_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram590_left.bind (run row27686Orientation.signs 32 0xa695a685a96595a385a3a693a983a382956263528261a94086b996b898b692a390a3a98352739671537197318621a9409840914098b675a390a38493a9838573827381738073763287a1967184719731a6218621a9409840914061a582a38493827381738073635253714031a621984084a787a380a3a2735273a0738073914375a1a4718471a37163715371437170317621))).map Grid.toRows)
private def box27686_20_gram591_run0 : Option (Grid 12) := box27686_20_gram591_run0Rows.map Grid.ofRows
private theorem box27686_20_gram591_run0_eq : (box27686_20_gram590_left.bind (run row27686Orientation.signs 32 0xa695a685a96595a385a3a693a983a382956263528261a94086b996b898b692a390a3a98352739671537197318621a9409840914098b675a390a38493a9838573827381738073763287a1967184719731a6218621a9409840914061a582a38493827381738073635253714031a621984084a787a380a3a2735273a0738073914375a1a4718471a37163715371437170317621)) = box27686_20_gram591_run0 := by decide +kernel

private def box27686_20_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram591_run0.bind (run row27686Orientation.signs 32 0xa695a685a96595a385a3a693a983a382956263528261a94086b996b898b692a390a3a98352739671537197318621a9409840914098b675a390a38493a9838573827381738073763287a1967184719731a621))).map Grid.toRows)
private def box27686_20_gram591_run32 : Option (Grid 12) := box27686_20_gram591_run32Rows.map Grid.ofRows
private theorem box27686_20_gram591_run32_eq : (box27686_20_gram591_run0.bind (run row27686Orientation.signs 32 0xa695a685a96595a385a3a693a983a382956263528261a94086b996b898b692a390a3a98352739671537197318621a9409840914098b675a390a38493a9838573827381738073763287a1967184719731a621)) = box27686_20_gram591_run32 := by decide +kernel

private def box27686_20_gram591_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram591_run32.bind (run row27686Orientation.signs 9 0xa695a685a96595a385a3a693a983a3829562))).map Grid.toRows)
private def box27686_20_gram591_run64 : Option (Grid 12) := box27686_20_gram591_run64Rows.map Grid.ofRows
private theorem box27686_20_gram591_run64_eq : (box27686_20_gram591_run32.bind (run row27686Orientation.signs 9 0xa695a685a96595a385a3a693a983a3829562)) = box27686_20_gram591_run64 := by decide +kernel

private theorem box27686_20_gram591_run : box27686_20_gram590_left.bind (run row27686Orientation.signs 73 0xa695a685a96595a385a3a693a983a382956263528261a94086b996b898b692a390a3a98352739671537197318621a9409840914098b675a390a38493a9838573827381738073763287a1967184719731a6218621a9409840914061a582a38493827381738073635253714031a621984084a787a380a3a2735273a0738073914375a1a4718471a37163715371437170317621) = box27686_20_gram591_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xa695a685a96595a385a3a693a983a382956263528261a94086b996b898b692a390a3a98352739671537197318621a9409840914098b675a390a38493a9838573827381738073763287a1967184719731a6218621a9409840914061a582a38493827381738073635253714031a621984084a787a380a3a2735273a0738073914375a1a4718471a37163715371437170317621 box27686_20_gram591_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xa695a685a96595a385a3a693a983a382956263528261a94086b996b898b692a390a3a98352739671537197318621a9409840914098b675a390a38493a9838573827381738073763287a1967184719731a621 box27686_20_gram591_run32_eq (box27686_20_gram591_run64_eq))

def box27686_20_gram591 : Tree 12 := .close 73 0xa695a685a96595a385a3a693a983a382956263528261a94086b996b898b692a390a3a98352739671537197318621a9409840914098b675a390a38493a9838573827381738073763287a1967184719731a6218621a9409840914061a582a38493827381738073635253714031a621984084a787a380a3a2735273a0738073914375a1a4718471a37163715371437170317621
private theorem box27686_20_gram591_checked : box27686_20_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram590_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram591_run (by decide +kernel)

private def box27686_20_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram590_right.bind (run row27686Orientation.signs 32 0x98b661a5a27396719731a62186217621a0212130321061a5a273827321737632a621632191402130321061a5a2732173a621213032108573a2732173a0737032537140312130321087a375a32173914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_20_gram592_run0 : Option (Grid 12) := box27686_20_gram592_run0Rows.map Grid.ofRows
private theorem box27686_20_gram592_run0_eq : (box27686_20_gram590_right.bind (run row27686Orientation.signs 32 0x98b661a5a27396719731a62186217621a0212130321061a5a273827321737632a621632191402130321061a5a2732173a621213032108573a2732173a0737032537140312130321087a375a32173914387a175a1a471a371537143717031)) = box27686_20_gram592_run0 := by decide +kernel

private def box27686_20_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram592_run0.bind (run row27686Orientation.signs 15 0x98b661a5a27396719731a62186217621a0212130321061a5a27382732173))).map Grid.toRows)
private def box27686_20_gram592_run32 : Option (Grid 12) := box27686_20_gram592_run32Rows.map Grid.ofRows
private theorem box27686_20_gram592_run32_eq : (box27686_20_gram592_run0.bind (run row27686Orientation.signs 15 0x98b661a5a27396719731a62186217621a0212130321061a5a27382732173)) = box27686_20_gram592_run32 := by decide +kernel

private theorem box27686_20_gram592_run : box27686_20_gram590_right.bind (run row27686Orientation.signs 47 0x98b661a5a27396719731a62186217621a0212130321061a5a273827321737632a621632191402130321061a5a2732173a621213032108573a2732173a0737032537140312130321087a375a32173914387a175a1a471a371537143717031) = box27686_20_gram592_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b661a5a27396719731a62186217621a0212130321061a5a273827321737632a621632191402130321061a5a2732173a621213032108573a2732173a0737032537140312130321087a375a32173914387a175a1a471a371537143717031 box27686_20_gram592_run0_eq (box27686_20_gram592_run32_eq)

private def box27686_20_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram592_run32 0 0 1 10 (123638568079815) false).map Grid.toRows)
private def box27686_20_gram592_left : Option (Grid 12) := box27686_20_gram592_leftRows.map Grid.ofRows
private theorem box27686_20_gram592_left_eq : splitChild? row27686Orientation.signs box27686_20_gram592_run32 0 0 1 10 (123638568079815) false = box27686_20_gram592_left := by decide +kernel

private def box27686_20_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram592_run32 0 0 1 10 (123638568079815) true).map Grid.toRows)
private def box27686_20_gram592_right : Option (Grid 12) := box27686_20_gram592_rightRows.map Grid.ofRows
private theorem box27686_20_gram592_right_eq : splitChild? row27686Orientation.signs box27686_20_gram592_run32 0 0 1 10 (123638568079815) true = box27686_20_gram592_right := by decide +kernel

private def box27686_20_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram592_left.bind (run row27686Orientation.signs 30 0x96b898b69671973186219840914084a761a587a382a390a380a38493a983a2738273a073807398539543763287a154a1a471a371a6216321a021a940))).map Grid.toRows)
private def box27686_20_gram593_run0 : Option (Grid 12) := box27686_20_gram593_run0Rows.map Grid.ofRows
private theorem box27686_20_gram593_run0_eq : (box27686_20_gram592_left.bind (run row27686Orientation.signs 30 0x96b898b69671973186219840914084a761a587a382a390a380a38493a983a2738273a073807398539543763287a154a1a471a371a6216321a021a940)) = box27686_20_gram593_run0 := by decide +kernel

private theorem box27686_20_gram593_run : box27686_20_gram592_left.bind (run row27686Orientation.signs 30 0x96b898b69671973186219840914084a761a587a382a390a380a38493a983a2738273a073807398539543763287a154a1a471a371a6216321a021a940) = box27686_20_gram593_run0 :=
  box27686_20_gram593_run0_eq

def box27686_20_gram593 : Tree 12 := .close 30 0x96b898b69671973186219840914084a761a587a382a390a380a38493a983a2738273a073807398539543763287a154a1a471a371a6216321a021a940
private theorem box27686_20_gram593_checked : box27686_20_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram592_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram593_run (by decide +kernel)

private def box27686_20_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram592_right.bind (run row27686Orientation.signs 32 0x409884a798b696a587a395a380a3a693a983a073a382873253718261a62186216321a940984086b996b898b661a575a390a3a98382738173807396718671a051a621a021a940984084a761a587a390a380a38493a983a273a073807350739853954387a175a154a1a471a371a621a940))).map Grid.toRows)
private def box27686_20_gram594_run0 : Option (Grid 12) := box27686_20_gram594_run0Rows.map Grid.ofRows
private theorem box27686_20_gram594_run0_eq : (box27686_20_gram592_right.bind (run row27686Orientation.signs 32 0x409884a798b696a587a395a380a3a693a983a073a382873253718261a62186216321a940984086b996b898b661a575a390a3a98382738173807396718671a051a621a021a940984084a761a587a390a380a38493a983a273a073807350739853954387a175a154a1a471a371a621a940)) = box27686_20_gram594_run0 := by decide +kernel

private def box27686_20_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram594_run0.bind (run row27686Orientation.signs 24 0x409884a798b696a587a395a380a3a693a983a073a382873253718261a62186216321a940984086b996b898b661a575a3))).map Grid.toRows)
private def box27686_20_gram594_run32 : Option (Grid 12) := box27686_20_gram594_run32Rows.map Grid.ofRows
private theorem box27686_20_gram594_run32_eq : (box27686_20_gram594_run0.bind (run row27686Orientation.signs 24 0x409884a798b696a587a395a380a3a693a983a073a382873253718261a62186216321a940984086b996b898b661a575a3)) = box27686_20_gram594_run32 := by decide +kernel

private theorem box27686_20_gram594_run : box27686_20_gram592_right.bind (run row27686Orientation.signs 56 0x409884a798b696a587a395a380a3a693a983a073a382873253718261a62186216321a940984086b996b898b661a575a390a3a98382738173807396718671a051a621a021a940984084a761a587a390a380a38493a983a273a073807350739853954387a175a154a1a471a371a621a940) = box27686_20_gram594_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x409884a798b696a587a395a380a3a693a983a073a382873253718261a62186216321a940984086b996b898b661a575a390a3a98382738173807396718671a051a621a021a940984084a761a587a390a380a38493a983a273a073807350739853954387a175a154a1a471a371a621a940 box27686_20_gram594_run0_eq (box27686_20_gram594_run32_eq)

def box27686_20_gram594 : Tree 12 := .close 56 0x409884a798b696a587a395a380a3a693a983a073a382873253718261a62186216321a940984086b996b898b661a575a390a3a98382738173807396718671a051a621a021a940984084a761a587a390a380a38493a983a273a073807350739853954387a175a154a1a471a371a621a940
private theorem box27686_20_gram594_checked : box27686_20_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram592_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram594_run (by decide +kernel)

def box27686_20_gram592 : Tree 12 := .split 47 0x98b661a5a27396719731a62186217621a0212130321061a5a273827321737632a621632191402130321061a5a2732173a621213032108573a2732173a0737032537140312130321087a375a32173914387a175a1a471a371537143717031 1 10 (123638568079815) box27686_20_gram593 box27686_20_gram594
private theorem box27686_20_gram592_checked : box27686_20_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram590_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram592_run box27686_20_gram592_left_eq box27686_20_gram592_right_eq box27686_20_gram593_checked box27686_20_gram594_checked

def box27686_20_gram590 : Tree 12 := .split 25 0x61a5a6212130321061a52173a6212130321061a5a273a6212130321061a5217376536352a62121303210a27352732173a371 1 7 (-59048429722669) box27686_20_gram591 box27686_20_gram592
private theorem box27686_20_gram590_checked : box27686_20_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram584_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram590_run box27686_20_gram590_left_eq box27686_20_gram590_right_eq box27686_20_gram591_checked box27686_20_gram592_checked

def box27686_20_gram584 : Tree 12 := .split 6 0x615253715273a95387a175a1 3 7 (5707186192698) box27686_20_gram585 box27686_20_gram590
theorem box27686_20_gram584_checked : box27686_20_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram583_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram584_run box27686_20_gram584_left_eq box27686_20_gram584_right_eq box27686_20_gram585_checked box27686_20_gram590_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
