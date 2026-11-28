module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.Bounds

/-! # Gram checks for row 23791 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram41_right.bind (run row23791Orientation.signs 32 0x856182618061425181328032548182613210615260528532813282615321502121303210b382b1826152813282612130321061528132b28142818261213032106152813282612130321061528132213032102130321021303210))).map Grid.toRows)
private def box23791_14_gram53_run0 : Option (Grid 12) := box23791_14_gram53_run0Rows.map Grid.ofRows
private theorem box23791_14_gram53_run0_eq : (box23791_14_gram41_right.bind (run row23791Orientation.signs 32 0x856182618061425181328032548182613210615260528532813282615321502121303210b382b1826152813282612130321061528132b28142818261213032106152813282612130321061528132213032102130321021303210)) = box23791_14_gram53_run0 := by decide +kernel

private def box23791_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram53_run0.bind (run row23791Orientation.signs 13 0x8561826180614251813280325481826132106152605285328132))).map Grid.toRows)
private def box23791_14_gram53_run32 : Option (Grid 12) := box23791_14_gram53_run32Rows.map Grid.ofRows
private theorem box23791_14_gram53_run32_eq : (box23791_14_gram53_run0.bind (run row23791Orientation.signs 13 0x8561826180614251813280325481826132106152605285328132)) = box23791_14_gram53_run32 := by decide +kernel

private theorem box23791_14_gram53_run : box23791_14_gram41_right.bind (run row23791Orientation.signs 45 0x856182618061425181328032548182613210615260528532813282615321502121303210b382b1826152813282612130321061528132b28142818261213032106152813282612130321061528132213032102130321021303210) = box23791_14_gram53_run32 :=
  run_from_eq row23791Orientation.signs 32 13 0x856182618061425181328032548182613210615260528532813282615321502121303210b382b1826152813282612130321061528132b28142818261213032106152813282612130321061528132213032102130321021303210 box23791_14_gram53_run0_eq (box23791_14_gram53_run32_eq)

private def box23791_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram53_run32 0 0 0 7 (147526048621545) false).map Grid.toRows)
private def box23791_14_gram53_left : Option (Grid 12) := box23791_14_gram53_leftRows.map Grid.ofRows
private theorem box23791_14_gram53_left_eq : splitChild? row23791Orientation.signs box23791_14_gram53_run32 0 0 0 7 (147526048621545) false = box23791_14_gram53_left := by decide +kernel

private def box23791_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram53_run32 0 0 0 7 (147526048621545) true).map Grid.toRows)
private def box23791_14_gram53_right : Option (Grid 12) := box23791_14_gram53_rightRows.map Grid.ofRows
private theorem box23791_14_gram53_right_eq : splitChild? row23791Orientation.signs box23791_14_gram53_run32 0 0 0 7 (147526048621545) true = box23791_14_gram53_right := by decide +kernel

private def box23791_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram53_left.bind (run row23791Orientation.signs 1 0x8421))).map Grid.toRows)
private def box23791_14_gram54_run0 : Option (Grid 12) := box23791_14_gram54_run0Rows.map Grid.ofRows
private theorem box23791_14_gram54_run0_eq : (box23791_14_gram53_left.bind (run row23791Orientation.signs 1 0x8421)) = box23791_14_gram54_run0 := by decide +kernel

private theorem box23791_14_gram54_run : box23791_14_gram53_left.bind (run row23791Orientation.signs 1 0x8421) = box23791_14_gram54_run0 :=
  box23791_14_gram54_run0_eq

private def box23791_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram54_run0 0 0 0 7 (137225486434718) false).map Grid.toRows)
private def box23791_14_gram54_left : Option (Grid 12) := box23791_14_gram54_leftRows.map Grid.ofRows
private theorem box23791_14_gram54_left_eq : splitChild? row23791Orientation.signs box23791_14_gram54_run0 0 0 0 7 (137225486434718) false = box23791_14_gram54_left := by decide +kernel

private def box23791_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram54_run0 0 0 0 7 (137225486434718) true).map Grid.toRows)
private def box23791_14_gram54_right : Option (Grid 12) := box23791_14_gram54_rightRows.map Grid.ofRows
private theorem box23791_14_gram54_right_eq : splitChild? row23791Orientation.signs box23791_14_gram54_run0 0 0 0 7 (137225486434718) true = box23791_14_gram54_right := by decide +kernel

private theorem box23791_14_gram55_run : box23791_14_gram54_left.bind (run row23791Orientation.signs 0 0x0) = box23791_14_gram54_left :=
  run_from_zero row23791Orientation.signs 0 box23791_14_gram54_left

private def box23791_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram54_left 0 0 1 2 (97816370442941) false).map Grid.toRows)
private def box23791_14_gram55_left : Option (Grid 12) := box23791_14_gram55_leftRows.map Grid.ofRows
private theorem box23791_14_gram55_left_eq : splitChild? row23791Orientation.signs box23791_14_gram54_left 0 0 1 2 (97816370442941) false = box23791_14_gram55_left := by decide +kernel

private def box23791_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram54_left 0 0 1 2 (97816370442941) true).map Grid.toRows)
private def box23791_14_gram55_right : Option (Grid 12) := box23791_14_gram55_rightRows.map Grid.ofRows
private theorem box23791_14_gram55_right_eq : splitChild? row23791Orientation.signs box23791_14_gram54_left 0 0 1 2 (97816370442941) true = box23791_14_gram55_right := by decide +kernel

private def box23791_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram55_left.bind (run row23791Orientation.signs 32 0x71b4b164b182b681648164717621649094a771b4b1849083b273975384b2b382b182648182618061745142519586b273b382813254818261b273b382853281328261b2739863b3826352615275328132b271826173215321732071203210))).map Grid.toRows)
private def box23791_14_gram56_run0 : Option (Grid 12) := box23791_14_gram56_run0Rows.map Grid.ofRows
private theorem box23791_14_gram56_run0_eq : (box23791_14_gram55_left.bind (run row23791Orientation.signs 32 0x71b4b164b182b681648164717621649094a771b4b1849083b273975384b2b382b182648182618061745142519586b273b382813254818261b273b382853281328261b2739863b3826352615275328132b271826173215321732071203210)) = box23791_14_gram56_run0 := by decide +kernel

private def box23791_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram56_run0.bind (run row23791Orientation.signs 15 0x71b4b164b182b681648164717621649094a771b4b1849083b273975384b2))).map Grid.toRows)
private def box23791_14_gram56_run32 : Option (Grid 12) := box23791_14_gram56_run32Rows.map Grid.ofRows
private theorem box23791_14_gram56_run32_eq : (box23791_14_gram56_run0.bind (run row23791Orientation.signs 15 0x71b4b164b182b681648164717621649094a771b4b1849083b273975384b2)) = box23791_14_gram56_run32 := by decide +kernel

private theorem box23791_14_gram56_run : box23791_14_gram55_left.bind (run row23791Orientation.signs 47 0x71b4b164b182b681648164717621649094a771b4b1849083b273975384b2b382b182648182618061745142519586b273b382813254818261b273b382853281328261b2739863b3826352615275328132b271826173215321732071203210) = box23791_14_gram56_run32 :=
  run_from_eq row23791Orientation.signs 32 15 0x71b4b164b182b681648164717621649094a771b4b1849083b273975384b2b382b182648182618061745142519586b273b382813254818261b273b382853281328261b2739863b3826352615275328132b271826173215321732071203210 box23791_14_gram56_run0_eq (box23791_14_gram56_run32_eq)

def box23791_14_gram56 : Tree 12 := .close 47 0x71b4b164b182b681648164717621649094a771b4b1849083b273975384b2b382b182648182618061745142519586b273b382813254818261b273b382853281328261b2739863b3826352615275328132b271826173215321732071203210
private theorem box23791_14_gram56_checked : box23791_14_gram56.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram56_run (by decide +kernel)

private def box23791_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram55_right.bind (run row23791Orientation.signs 32 0x84b242818461642164a0a690a0b7a07664859083b273b07384b2a692b382b082a07282618061425140519231549021307620321094a7a297918692839083b27398639753b38263526152605281328261806174517321532150212130712032109586b2739863b382635261526052853275328132b27182617321532150212130732071203210))).map Grid.toRows)
private def box23791_14_gram57_run0 : Option (Grid 12) := box23791_14_gram57_run0Rows.map Grid.ofRows
private theorem box23791_14_gram57_run0_eq : (box23791_14_gram55_right.bind (run row23791Orientation.signs 32 0x84b242818461642164a0a690a0b7a07664859083b273b07384b2a692b382b082a07282618061425140519231549021307620321094a7a297918692839083b27398639753b38263526152605281328261806174517321532150212130712032109586b2739863b382635261526052853275328132b27182617321532150212130732071203210)) = box23791_14_gram57_run0 := by decide +kernel

private def box23791_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram57_run0.bind (run row23791Orientation.signs 32 0x84b242818461642164a0a690a0b7a07664859083b273b07384b2a692b382b082a07282618061425140519231549021307620321094a7a297918692839083b27398639753b382))).map Grid.toRows)
private def box23791_14_gram57_run32 : Option (Grid 12) := box23791_14_gram57_run32Rows.map Grid.ofRows
private theorem box23791_14_gram57_run32_eq : (box23791_14_gram57_run0.bind (run row23791Orientation.signs 32 0x84b242818461642164a0a690a0b7a07664859083b273b07384b2a692b382b082a07282618061425140519231549021307620321094a7a297918692839083b27398639753b382)) = box23791_14_gram57_run32 := by decide +kernel

private def box23791_14_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram57_run32.bind (run row23791Orientation.signs 3 0x84b242818461))).map Grid.toRows)
private def box23791_14_gram57_run64 : Option (Grid 12) := box23791_14_gram57_run64Rows.map Grid.ofRows
private theorem box23791_14_gram57_run64_eq : (box23791_14_gram57_run32.bind (run row23791Orientation.signs 3 0x84b242818461)) = box23791_14_gram57_run64 := by decide +kernel

private theorem box23791_14_gram57_run : box23791_14_gram55_right.bind (run row23791Orientation.signs 67 0x84b242818461642164a0a690a0b7a07664859083b273b07384b2a692b382b082a07282618061425140519231549021307620321094a7a297918692839083b27398639753b38263526152605281328261806174517321532150212130712032109586b2739863b382635261526052853275328132b27182617321532150212130732071203210) = box23791_14_gram57_run64 :=
  run_from_eq row23791Orientation.signs 32 35 0x84b242818461642164a0a690a0b7a07664859083b273b07384b2a692b382b082a07282618061425140519231549021307620321094a7a297918692839083b27398639753b38263526152605281328261806174517321532150212130712032109586b2739863b382635261526052853275328132b27182617321532150212130732071203210 box23791_14_gram57_run0_eq (run_from_eq row23791Orientation.signs 32 3 0x84b242818461642164a0a690a0b7a07664859083b273b07384b2a692b382b082a07282618061425140519231549021307620321094a7a297918692839083b27398639753b382 box23791_14_gram57_run32_eq (box23791_14_gram57_run64_eq))

def box23791_14_gram57 : Tree 12 := .close 67 0x84b242818461642164a0a690a0b7a07664859083b273b07384b2a692b382b082a07282618061425140519231549021307620321094a7a297918692839083b27398639753b38263526152605281328261806174517321532150212130712032109586b2739863b382635261526052853275328132b27182617321532150212130732071203210
private theorem box23791_14_gram57_checked : box23791_14_gram57.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram57_run (by decide +kernel)

def box23791_14_gram55 : Tree 12 := .split 0 0x0 1 2 (97816370442941) box23791_14_gram56 box23791_14_gram57
private theorem box23791_14_gram55_checked : box23791_14_gram55.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram55_run box23791_14_gram55_left_eq box23791_14_gram55_right_eq box23791_14_gram56_checked box23791_14_gram57_checked

private def box23791_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram54_right.bind (run row23791Orientation.signs 32 0x94a797a4b27384b2b3827481648142814061946094a7b27384b2b3827481648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382b273b382b273b382b273b382b273b382b273b382b273b382b2879753873275328721732173207120))).map Grid.toRows)
private def box23791_14_gram58_run0 : Option (Grid 12) := box23791_14_gram58_run0Rows.map Grid.ofRows
private theorem box23791_14_gram58_run0_eq : (box23791_14_gram54_right.bind (run row23791Orientation.signs 32 0x94a797a4b27384b2b3827481648142814061946094a7b27384b2b3827481648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382b273b382b273b382b273b382b273b382b273b382b273b382b2879753873275328721732173207120)) = box23791_14_gram58_run0 := by decide +kernel

private def box23791_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram58_run0.bind (run row23791Orientation.signs 18 0x94a797a4b27384b2b3827481648142814061946094a7b27384b2b3827481648142814061))).map Grid.toRows)
private def box23791_14_gram58_run32 : Option (Grid 12) := box23791_14_gram58_run32Rows.map Grid.ofRows
private theorem box23791_14_gram58_run32_eq : (box23791_14_gram58_run0.bind (run row23791Orientation.signs 18 0x94a797a4b27384b2b3827481648142814061946094a7b27384b2b3827481648142814061)) = box23791_14_gram58_run32 := by decide +kernel

private theorem box23791_14_gram58_run : box23791_14_gram54_right.bind (run row23791Orientation.signs 50 0x94a797a4b27384b2b3827481648142814061946094a7b27384b2b3827481648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382b273b382b273b382b273b382b273b382b273b382b273b382b2879753873275328721732173207120) = box23791_14_gram58_run32 :=
  run_from_eq row23791Orientation.signs 32 18 0x94a797a4b27384b2b3827481648142814061946094a7b27384b2b3827481648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382b273b382b273b382b273b382b273b382b273b382b273b382b2879753873275328721732173207120 box23791_14_gram58_run0_eq (box23791_14_gram58_run32_eq)

private def box23791_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram58_run32 0 0 1 2 (97816370442941) false).map Grid.toRows)
private def box23791_14_gram58_left : Option (Grid 12) := box23791_14_gram58_leftRows.map Grid.ofRows
private theorem box23791_14_gram58_left_eq : splitChild? row23791Orientation.signs box23791_14_gram58_run32 0 0 1 2 (97816370442941) false = box23791_14_gram58_left := by decide +kernel

private def box23791_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram58_run32 0 0 1 2 (97816370442941) true).map Grid.toRows)
private def box23791_14_gram58_right : Option (Grid 12) := box23791_14_gram58_rightRows.map Grid.ofRows
private theorem box23791_14_gram58_right_eq : splitChild? row23791Orientation.signs box23791_14_gram58_run32 0 0 1 2 (97816370442941) true = box23791_14_gram58_right := by decide +kernel

private def box23791_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram58_left.bind (run row23791Orientation.signs 17 0x429894a797a492839863975384b26352428174617621732153216490946071203210))).map Grid.toRows)
private def box23791_14_gram59_run0 : Option (Grid 12) := box23791_14_gram59_run0Rows.map Grid.ofRows
private theorem box23791_14_gram59_run0_eq : (box23791_14_gram58_left.bind (run row23791Orientation.signs 17 0x429894a797a492839863975384b26352428174617621732153216490946071203210)) = box23791_14_gram59_run0 := by decide +kernel

private theorem box23791_14_gram59_run : box23791_14_gram58_left.bind (run row23791Orientation.signs 17 0x429894a797a492839863975384b26352428174617621732153216490946071203210) = box23791_14_gram59_run0 :=
  box23791_14_gram59_run0_eq

def box23791_14_gram59 : Tree 12 := .close 17 0x429894a797a492839863975384b26352428174617621732153216490946071203210
private theorem box23791_14_gram59_checked : box23791_14_gram59.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram59_run (by decide +kernel)

private def box23791_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram58_right.bind (run row23791Orientation.signs 22 0x94a79486987597a49863975384b2635285327532748164814281826187217321532164909460213071203210))).map Grid.toRows)
private def box23791_14_gram60_run0 : Option (Grid 12) := box23791_14_gram60_run0Rows.map Grid.ofRows
private theorem box23791_14_gram60_run0_eq : (box23791_14_gram58_right.bind (run row23791Orientation.signs 22 0x94a79486987597a49863975384b2635285327532748164814281826187217321532164909460213071203210)) = box23791_14_gram60_run0 := by decide +kernel

private theorem box23791_14_gram60_run : box23791_14_gram58_right.bind (run row23791Orientation.signs 22 0x94a79486987597a49863975384b2635285327532748164814281826187217321532164909460213071203210) = box23791_14_gram60_run0 :=
  box23791_14_gram60_run0_eq

def box23791_14_gram60 : Tree 12 := .close 22 0x94a79486987597a49863975384b2635285327532748164814281826187217321532164909460213071203210
private theorem box23791_14_gram60_checked : box23791_14_gram60.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram60_run (by decide +kernel)

def box23791_14_gram58 : Tree 12 := .split 50 0x94a797a4b27384b2b3827481648142814061946094a7b27384b2b3827481648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382b273b382b273b382b273b382b273b382b273b382b273b382b2879753873275328721732173207120 1 2 (97816370442941) box23791_14_gram59 box23791_14_gram60
private theorem box23791_14_gram58_checked : box23791_14_gram58.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram58_run box23791_14_gram58_left_eq box23791_14_gram58_right_eq box23791_14_gram59_checked box23791_14_gram60_checked

def box23791_14_gram54 : Tree 12 := .split 1 0x8421 0 7 (137225486434718) box23791_14_gram55 box23791_14_gram58
private theorem box23791_14_gram54_checked : box23791_14_gram54.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram54_run box23791_14_gram54_left_eq box23791_14_gram54_right_eq box23791_14_gram55_checked box23791_14_gram58_checked

private def box23791_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram53_right.bind (run row23791Orientation.signs 32 0x84b2648142814061b27384b2b38264814281b27384b2b3824281b27384b2b3824281b27384b2b382428184b24281b27384b2b3824281b27384b2b382b273b382b273b382b273b382b271b27375328421732173207120))).map Grid.toRows)
private def box23791_14_gram61_run0 : Option (Grid 12) := box23791_14_gram61_run0Rows.map Grid.ofRows
private theorem box23791_14_gram61_run0_eq : (box23791_14_gram53_right.bind (run row23791Orientation.signs 32 0x84b2648142814061b27384b2b38264814281b27384b2b3824281b27384b2b3824281b27384b2b382428184b24281b27384b2b3824281b27384b2b382b273b382b273b382b273b382b271b27375328421732173207120)) = box23791_14_gram61_run0 := by decide +kernel

private def box23791_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram61_run0.bind (run row23791Orientation.signs 11 0x84b2648142814061b27384b2b38264814281b27384b2))).map Grid.toRows)
private def box23791_14_gram61_run32 : Option (Grid 12) := box23791_14_gram61_run32Rows.map Grid.ofRows
private theorem box23791_14_gram61_run32_eq : (box23791_14_gram61_run0.bind (run row23791Orientation.signs 11 0x84b2648142814061b27384b2b38264814281b27384b2)) = box23791_14_gram61_run32 := by decide +kernel

private theorem box23791_14_gram61_run : box23791_14_gram53_right.bind (run row23791Orientation.signs 43 0x84b2648142814061b27384b2b38264814281b27384b2b3824281b27384b2b3824281b27384b2b382428184b24281b27384b2b3824281b27384b2b382b273b382b273b382b273b382b271b27375328421732173207120) = box23791_14_gram61_run32 :=
  run_from_eq row23791Orientation.signs 32 11 0x84b2648142814061b27384b2b38264814281b27384b2b3824281b27384b2b3824281b27384b2b382428184b24281b27384b2b3824281b27384b2b382b273b382b273b382b273b382b271b27375328421732173207120 box23791_14_gram61_run0_eq (box23791_14_gram61_run32_eq)

private def box23791_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram61_run32 0 0 0 7 (157826610808372) false).map Grid.toRows)
private def box23791_14_gram61_left : Option (Grid 12) := box23791_14_gram61_leftRows.map Grid.ofRows
private theorem box23791_14_gram61_left_eq : splitChild? row23791Orientation.signs box23791_14_gram61_run32 0 0 0 7 (157826610808372) false = box23791_14_gram61_left := by decide +kernel

private def box23791_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram61_run32 0 0 0 7 (157826610808372) true).map Grid.toRows)
private def box23791_14_gram61_right : Option (Grid 12) := box23791_14_gram61_rightRows.map Grid.ofRows
private theorem box23791_14_gram61_right_eq : splitChild? row23791Orientation.signs box23791_14_gram61_run32 0 0 0 7 (157826610808372) true = box23791_14_gram61_right := by decide +kernel

private def box23791_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram61_left.bind (run row23791Orientation.signs 24 0x8741874074a994a797a484b2746140616490946094a797a4b27397538732753264817461406187217621732194607120))).map Grid.toRows)
private def box23791_14_gram62_run0 : Option (Grid 12) := box23791_14_gram62_run0Rows.map Grid.ofRows
private theorem box23791_14_gram62_run0_eq : (box23791_14_gram61_left.bind (run row23791Orientation.signs 24 0x8741874074a994a797a484b2746140616490946094a797a4b27397538732753264817461406187217621732194607120)) = box23791_14_gram62_run0 := by decide +kernel

private theorem box23791_14_gram62_run : box23791_14_gram61_left.bind (run row23791Orientation.signs 24 0x8741874074a994a797a484b2746140616490946094a797a4b27397538732753264817461406187217621732194607120) = box23791_14_gram62_run0 :=
  box23791_14_gram62_run0_eq

def box23791_14_gram62 : Tree 12 := .close 24 0x8741874074a994a797a484b2746140616490946094a797a4b27397538732753264817461406187217621732194607120
private theorem box23791_14_gram62_checked : box23791_14_gram62.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram62_run (by decide +kernel)

private def box23791_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram61_right.bind (run row23791Orientation.signs 32 0x874074a994a797a484b24281746140616490946074a994a797a46481746140616490946094a797a484b26481428174614061946094a797a4b27384b2b38274816481428194a797a4b27387b284b2b3829460746094a797a4b27397538732648142815371746140617621946073207120))).map Grid.toRows)
private def box23791_14_gram63_run0 : Option (Grid 12) := box23791_14_gram63_run0Rows.map Grid.ofRows
private theorem box23791_14_gram63_run0_eq : (box23791_14_gram61_right.bind (run row23791Orientation.signs 32 0x874074a994a797a484b24281746140616490946074a994a797a46481746140616490946094a797a484b26481428174614061946094a797a4b27384b2b38274816481428194a797a4b27387b284b2b3829460746094a797a4b27397538732648142815371746140617621946073207120)) = box23791_14_gram63_run0 := by decide +kernel

private def box23791_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram63_run0.bind (run row23791Orientation.signs 24 0x874074a994a797a484b24281746140616490946074a994a797a46481746140616490946094a797a484b2648142817461))).map Grid.toRows)
private def box23791_14_gram63_run32 : Option (Grid 12) := box23791_14_gram63_run32Rows.map Grid.ofRows
private theorem box23791_14_gram63_run32_eq : (box23791_14_gram63_run0.bind (run row23791Orientation.signs 24 0x874074a994a797a484b24281746140616490946074a994a797a46481746140616490946094a797a484b2648142817461)) = box23791_14_gram63_run32 := by decide +kernel

private theorem box23791_14_gram63_run : box23791_14_gram61_right.bind (run row23791Orientation.signs 56 0x874074a994a797a484b24281746140616490946074a994a797a46481746140616490946094a797a484b26481428174614061946094a797a4b27384b2b38274816481428194a797a4b27387b284b2b3829460746094a797a4b27397538732648142815371746140617621946073207120) = box23791_14_gram63_run32 :=
  run_from_eq row23791Orientation.signs 32 24 0x874074a994a797a484b24281746140616490946074a994a797a46481746140616490946094a797a484b26481428174614061946094a797a4b27384b2b38274816481428194a797a4b27387b284b2b3829460746094a797a4b27397538732648142815371746140617621946073207120 box23791_14_gram63_run0_eq (box23791_14_gram63_run32_eq)

def box23791_14_gram63 : Tree 12 := .close 56 0x874074a994a797a484b24281746140616490946074a994a797a46481746140616490946094a797a484b26481428174614061946094a797a4b27384b2b38274816481428194a797a4b27387b284b2b3829460746094a797a4b27397538732648142815371746140617621946073207120
private theorem box23791_14_gram63_checked : box23791_14_gram63.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram63_run (by decide +kernel)

def box23791_14_gram61 : Tree 12 := .split 43 0x84b2648142814061b27384b2b38264814281b27384b2b3824281b27384b2b3824281b27384b2b382428184b24281b27384b2b3824281b27384b2b382b273b382b273b382b273b382b271b27375328421732173207120 0 7 (157826610808372) box23791_14_gram62 box23791_14_gram63
private theorem box23791_14_gram61_checked : box23791_14_gram61.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram61_run box23791_14_gram61_left_eq box23791_14_gram61_right_eq box23791_14_gram62_checked box23791_14_gram63_checked

def box23791_14_gram53 : Tree 12 := .split 45 0x856182618061425181328032548182613210615260528532813282615321502121303210b382b1826152813282612130321061528132b28142818261213032106152813282612130321061528132213032102130321021303210 0 7 (147526048621545) box23791_14_gram54 box23791_14_gram61
theorem box23791_14_gram53_checked : box23791_14_gram53.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram53_run box23791_14_gram53_left_eq box23791_14_gram53_right_eq box23791_14_gram54_checked box23791_14_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
