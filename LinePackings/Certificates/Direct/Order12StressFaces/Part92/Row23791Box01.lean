module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23791 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23791_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23791Pattern row23791Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box23791_1_start : Option (Grid 12) := box23791_1_startRows.map Grid.ofRows
private theorem box23791_1_start_eq : (some (angleStart row23791Pattern row23791Cuts (204157319045446, 204526754952379))) = box23791_1_start := by decide +kernel

private def box23791_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_start.bind (run row23791Orientation.signs 6 0x213032107382216021303210))).map Grid.toRows)
private def box23791_1_gram0_run0 : Option (Grid 12) := box23791_1_gram0_run0Rows.map Grid.ofRows
private theorem box23791_1_gram0_run0_eq : (box23791_1_start.bind (run row23791Orientation.signs 6 0x213032107382216021303210)) = box23791_1_gram0_run0 := by decide +kernel

private theorem box23791_1_gram0_run : box23791_1_start.bind (run row23791Orientation.signs 6 0x213032107382216021303210) = box23791_1_gram0_run0 :=
  box23791_1_gram0_run0_eq

private def box23791_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram0_run0 0 0 0 7 (115024052789747) false).map Grid.toRows)
private def box23791_1_gram0_left : Option (Grid 12) := box23791_1_gram0_leftRows.map Grid.ofRows
private theorem box23791_1_gram0_left_eq : splitChild? row23791Orientation.signs box23791_1_gram0_run0 0 0 0 7 (115024052789747) false = box23791_1_gram0_left := by decide +kernel

private def box23791_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram0_run0 0 0 0 7 (115024052789747) true).map Grid.toRows)
private def box23791_1_gram0_right : Option (Grid 12) := box23791_1_gram0_rightRows.map Grid.ofRows
private theorem box23791_1_gram0_right_eq : splitChild? row23791Orientation.signs box23791_1_gram0_run0 0 0 0 7 (115024052789747) true = box23791_1_gram0_right := by decide +kernel

private def box23791_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram0_left.bind (run row23791Orientation.signs 4 0x9753213073203210))).map Grid.toRows)
private def box23791_1_gram1_run0 : Option (Grid 12) := box23791_1_gram1_run0Rows.map Grid.ofRows
private theorem box23791_1_gram1_run0_eq : (box23791_1_gram0_left.bind (run row23791Orientation.signs 4 0x9753213073203210)) = box23791_1_gram1_run0 := by decide +kernel

private theorem box23791_1_gram1_run : box23791_1_gram0_left.bind (run row23791Orientation.signs 4 0x9753213073203210) = box23791_1_gram1_run0 :=
  box23791_1_gram1_run0_eq

private def box23791_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram1_run0 0 0 0 7 (70509605231009) false).map Grid.toRows)
private def box23791_1_gram1_left : Option (Grid 12) := box23791_1_gram1_leftRows.map Grid.ofRows
private theorem box23791_1_gram1_left_eq : splitChild? row23791Orientation.signs box23791_1_gram1_run0 0 0 0 7 (70509605231009) false = box23791_1_gram1_left := by decide +kernel

private def box23791_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram1_run0 0 0 0 7 (70509605231009) true).map Grid.toRows)
private def box23791_1_gram1_right : Option (Grid 12) := box23791_1_gram1_rightRows.map Grid.ofRows
private theorem box23791_1_gram1_right_eq : splitChild? row23791Orientation.signs box23791_1_gram1_run0 0 0 0 7 (70509605231009) true = box23791_1_gram1_right := by decide +kernel

private def box23791_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram1_left.bind (run row23791Orientation.signs 6 0x706276909760762076817130))).map Grid.toRows)
private def box23791_1_gram2_run0 : Option (Grid 12) := box23791_1_gram2_run0Rows.map Grid.ofRows
private theorem box23791_1_gram2_run0_eq : (box23791_1_gram1_left.bind (run row23791Orientation.signs 6 0x706276909760762076817130)) = box23791_1_gram2_run0 := by decide +kernel

private theorem box23791_1_gram2_run : box23791_1_gram1_left.bind (run row23791Orientation.signs 6 0x706276909760762076817130) = box23791_1_gram2_run0 :=
  box23791_1_gram2_run0_eq

def box23791_1_gram2 : Tree 12 := .close 6 0x706276909760762076817130
private theorem box23791_1_gram2_checked : box23791_1_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box23791_1_gram2_run (by decide +kernel)

private def box23791_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram1_right.bind (run row23791Orientation.signs 1 0x7395))).map Grid.toRows)
private def box23791_1_gram3_run0 : Option (Grid 12) := box23791_1_gram3_run0Rows.map Grid.ofRows
private theorem box23791_1_gram3_run0_eq : (box23791_1_gram1_right.bind (run row23791Orientation.signs 1 0x7395)) = box23791_1_gram3_run0 := by decide +kernel

private theorem box23791_1_gram3_run : box23791_1_gram1_right.bind (run row23791Orientation.signs 1 0x7395) = box23791_1_gram3_run0 :=
  box23791_1_gram3_run0_eq

private def box23791_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram3_run0 0 0 1 2 (78204874920813) false).map Grid.toRows)
private def box23791_1_gram3_left : Option (Grid 12) := box23791_1_gram3_leftRows.map Grid.ofRows
private theorem box23791_1_gram3_left_eq : splitChild? row23791Orientation.signs box23791_1_gram3_run0 0 0 1 2 (78204874920813) false = box23791_1_gram3_left := by decide +kernel

private def box23791_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram3_run0 0 0 1 2 (78204874920813) true).map Grid.toRows)
private def box23791_1_gram3_right : Option (Grid 12) := box23791_1_gram3_rightRows.map Grid.ofRows
private theorem box23791_1_gram3_right_eq : splitChild? row23791Orientation.signs box23791_1_gram3_run0 0 0 1 2 (78204874920813) true = box23791_1_gram3_right := by decide +kernel

private def box23791_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram3_left.bind (run row23791Orientation.signs 32 0xb18291628132803264818261b28791869863635287326432813282618061321073956352615275328132876182619231976021607620732071206310321073956152605281328261532150212160605275328132502191607320612042103210))).map Grid.toRows)
private def box23791_1_gram4_run0 : Option (Grid 12) := box23791_1_gram4_run0Rows.map Grid.ofRows
private theorem box23791_1_gram4_run0_eq : (box23791_1_gram3_left.bind (run row23791Orientation.signs 32 0xb18291628132803264818261b28791869863635287326432813282618061321073956352615275328132876182619231976021607620732071206310321073956152605281328261532150212160605275328132502191607320612042103210)) = box23791_1_gram4_run0 := by decide +kernel

private def box23791_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram4_run0.bind (run row23791Orientation.signs 16 0xb18291628132803264818261b287918698636352873264328132826180613210))).map Grid.toRows)
private def box23791_1_gram4_run32 : Option (Grid 12) := box23791_1_gram4_run32Rows.map Grid.ofRows
private theorem box23791_1_gram4_run32_eq : (box23791_1_gram4_run0.bind (run row23791Orientation.signs 16 0xb18291628132803264818261b287918698636352873264328132826180613210)) = box23791_1_gram4_run32 := by decide +kernel

private theorem box23791_1_gram4_run : box23791_1_gram3_left.bind (run row23791Orientation.signs 48 0xb18291628132803264818261b28791869863635287326432813282618061321073956352615275328132876182619231976021607620732071206310321073956152605281328261532150212160605275328132502191607320612042103210) = box23791_1_gram4_run32 :=
  run_from_eq row23791Orientation.signs 32 16 0xb18291628132803264818261b28791869863635287326432813282618061321073956352615275328132876182619231976021607620732071206310321073956152605281328261532150212160605275328132502191607320612042103210 box23791_1_gram4_run0_eq (box23791_1_gram4_run32_eq)

private def box23791_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram4_run32 0 0 0 7 (92766829010378) false).map Grid.toRows)
private def box23791_1_gram4_left : Option (Grid 12) := box23791_1_gram4_leftRows.map Grid.ofRows
private theorem box23791_1_gram4_left_eq : splitChild? row23791Orientation.signs box23791_1_gram4_run32 0 0 0 7 (92766829010378) false = box23791_1_gram4_left := by decide +kernel

private def box23791_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram4_run32 0 0 0 7 (92766829010378) true).map Grid.toRows)
private def box23791_1_gram4_right : Option (Grid 12) := box23791_1_gram4_rightRows.map Grid.ofRows
private theorem box23791_1_gram4_right_eq : splitChild? row23791Orientation.signs box23791_1_gram4_run32 0 0 0 7 (92766829010378) true = box23791_1_gram4_right := by decide +kernel

private def box23791_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram4_left.bind (run row23791Orientation.signs 32 0x731071a991a7a176739571b4b184b182753284b1745184705470976071607430a697b287739571b4b184745375628432438187617690847097608720762073207120))).map Grid.toRows)
private def box23791_1_gram5_run0 : Option (Grid 12) := box23791_1_gram5_run0Rows.map Grid.ofRows
private theorem box23791_1_gram5_run0_eq : (box23791_1_gram4_left.bind (run row23791Orientation.signs 32 0x731071a991a7a176739571b4b184b182753284b1745184705470976071607430a697b287739571b4b184745375628432438187617690847097608720762073207120)) = box23791_1_gram5_run0 := by decide +kernel

private def box23791_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram5_run0.bind (run row23791Orientation.signs 1 0x7310))).map Grid.toRows)
private def box23791_1_gram5_run32 : Option (Grid 12) := box23791_1_gram5_run32Rows.map Grid.ofRows
private theorem box23791_1_gram5_run32_eq : (box23791_1_gram5_run0.bind (run row23791Orientation.signs 1 0x7310)) = box23791_1_gram5_run32 := by decide +kernel

private theorem box23791_1_gram5_run : box23791_1_gram4_left.bind (run row23791Orientation.signs 33 0x731071a991a7a176739571b4b184b182753284b1745184705470976071607430a697b287739571b4b184745375628432438187617690847097608720762073207120) = box23791_1_gram5_run32 :=
  run_from_eq row23791Orientation.signs 32 1 0x731071a991a7a176739571b4b184b182753284b1745184705470976071607430a697b287739571b4b184745375628432438187617690847097608720762073207120 box23791_1_gram5_run0_eq (box23791_1_gram5_run32_eq)

def box23791_1_gram5 : Tree 12 := .close 33 0x731071a991a7a176739571b4b184b182753284b1745184705470976071607430a697b287739571b4b184745375628432438187617690847097608720762073207120
private theorem box23791_1_gram5_checked : box23791_1_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box23791_1_gram5_run (by decide +kernel)

private def box23791_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram4_right.bind (run row23791Orientation.signs 2 0x74607620))).map Grid.toRows)
private def box23791_1_gram6_run0 : Option (Grid 12) := box23791_1_gram6_run0Rows.map Grid.ofRows
private theorem box23791_1_gram6_run0_eq : (box23791_1_gram4_right.bind (run row23791Orientation.signs 2 0x74607620)) = box23791_1_gram6_run0 := by decide +kernel

private theorem box23791_1_gram6_run : box23791_1_gram4_right.bind (run row23791Orientation.signs 2 0x74607620) = box23791_1_gram6_run0 :=
  box23791_1_gram6_run0_eq

private def box23791_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram6_run0 0 0 1 2 (64149884885244) false).map Grid.toRows)
private def box23791_1_gram6_left : Option (Grid 12) := box23791_1_gram6_leftRows.map Grid.ofRows
private theorem box23791_1_gram6_left_eq : splitChild? row23791Orientation.signs box23791_1_gram6_run0 0 0 1 2 (64149884885244) false = box23791_1_gram6_left := by decide +kernel

private def box23791_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram6_run0 0 0 1 2 (64149884885244) true).map Grid.toRows)
private def box23791_1_gram6_right : Option (Grid 12) := box23791_1_gram6_rightRows.map Grid.ofRows
private theorem box23791_1_gram6_right_eq : splitChild? row23791Orientation.signs box23791_1_gram6_run0 0 0 1 2 (64149884885244) true = box23791_1_gram6_right := by decide +kernel

private def box23791_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram6_left.bind (run row23791Orientation.signs 12 0x751071b4b184b18275328132826173513251502171206120))).map Grid.toRows)
private def box23791_1_gram7_run0 : Option (Grid 12) := box23791_1_gram7_run0Rows.map Grid.ofRows
private theorem box23791_1_gram7_run0_eq : (box23791_1_gram6_left.bind (run row23791Orientation.signs 12 0x751071b4b184b18275328132826173513251502171206120)) = box23791_1_gram7_run0 := by decide +kernel

private theorem box23791_1_gram7_run : box23791_1_gram6_left.bind (run row23791Orientation.signs 12 0x751071b4b184b18275328132826173513251502171206120) = box23791_1_gram7_run0 :=
  box23791_1_gram7_run0_eq

def box23791_1_gram7 : Tree 12 := .close 12 0x751071b4b184b18275328132826173513251502171206120
private theorem box23791_1_gram7_checked : box23791_1_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box23791_1_gram7_run (by decide +kernel)

private def box23791_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram6_right.bind (run row23791Orientation.signs 12 0x71b4b184b1828132826174606410b273b382615271203210))).map Grid.toRows)
private def box23791_1_gram8_run0 : Option (Grid 12) := box23791_1_gram8_run0Rows.map Grid.ofRows
private theorem box23791_1_gram8_run0_eq : (box23791_1_gram6_right.bind (run row23791Orientation.signs 12 0x71b4b184b1828132826174606410b273b382615271203210)) = box23791_1_gram8_run0 := by decide +kernel

private theorem box23791_1_gram8_run : box23791_1_gram6_right.bind (run row23791Orientation.signs 12 0x71b4b184b1828132826174606410b273b382615271203210) = box23791_1_gram8_run0 :=
  box23791_1_gram8_run0_eq

def box23791_1_gram8 : Tree 12 := .close 12 0x71b4b184b1828132826174606410b273b382615271203210
private theorem box23791_1_gram8_checked : box23791_1_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box23791_1_gram8_run (by decide +kernel)

def box23791_1_gram6 : Tree 12 := .split 2 0x74607620 1 2 (64149884885244) box23791_1_gram7 box23791_1_gram8
private theorem box23791_1_gram6_checked : box23791_1_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box23791_1_gram6_run box23791_1_gram6_left_eq box23791_1_gram6_right_eq box23791_1_gram7_checked box23791_1_gram8_checked

def box23791_1_gram4 : Tree 12 := .split 48 0xb18291628132803264818261b28791869863635287326432813282618061321073956352615275328132876182619231976021607620732071206310321073956152605281328261532150212160605275328132502191607320612042103210 0 7 (92766829010378) box23791_1_gram5 box23791_1_gram6
private theorem box23791_1_gram4_checked : box23791_1_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box23791_1_gram4_run box23791_1_gram4_left_eq box23791_1_gram4_right_eq box23791_1_gram5_checked box23791_1_gram6_checked

private def box23791_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram3_right.bind (run row23791Orientation.signs 32 0x71b4b1827451748054707460872071b4b184b273b382b1828732753284326432813280327681826180616451425150215470745021307320712032107395b273b382635261526052873275328132548182615021213073203210b2877395975361528732853275328132213073203210))).map Grid.toRows)
private def box23791_1_gram9_run0 : Option (Grid 12) := box23791_1_gram9_run0Rows.map Grid.ofRows
private theorem box23791_1_gram9_run0_eq : (box23791_1_gram3_right.bind (run row23791Orientation.signs 32 0x71b4b1827451748054707460872071b4b184b273b382b1828732753284326432813280327681826180616451425150215470745021307320712032107395b273b382635261526052873275328132548182615021213073203210b2877395975361528732853275328132213073203210)) = box23791_1_gram9_run0 := by decide +kernel

private def box23791_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram9_run0.bind (run row23791Orientation.signs 24 0x71b4b1827451748054707460872071b4b184b273b382b182873275328432643281328032768182618061645142515021))).map Grid.toRows)
private def box23791_1_gram9_run32 : Option (Grid 12) := box23791_1_gram9_run32Rows.map Grid.ofRows
private theorem box23791_1_gram9_run32_eq : (box23791_1_gram9_run0.bind (run row23791Orientation.signs 24 0x71b4b1827451748054707460872071b4b184b273b382b182873275328432643281328032768182618061645142515021)) = box23791_1_gram9_run32 := by decide +kernel

private theorem box23791_1_gram9_run : box23791_1_gram3_right.bind (run row23791Orientation.signs 56 0x71b4b1827451748054707460872071b4b184b273b382b1828732753284326432813280327681826180616451425150215470745021307320712032107395b273b382635261526052873275328132548182615021213073203210b2877395975361528732853275328132213073203210) = box23791_1_gram9_run32 :=
  run_from_eq row23791Orientation.signs 32 24 0x71b4b1827451748054707460872071b4b184b273b382b1828732753284326432813280327681826180616451425150215470745021307320712032107395b273b382635261526052873275328132548182615021213073203210b2877395975361528732853275328132213073203210 box23791_1_gram9_run0_eq (box23791_1_gram9_run32_eq)

def box23791_1_gram9 : Tree 12 := .close 56 0x71b4b1827451748054707460872071b4b184b273b382b1828732753284326432813280327681826180616451425150215470745021307320712032107395b273b382635261526052873275328132548182615021213073203210b2877395975361528732853275328132213073203210
private theorem box23791_1_gram9_checked : box23791_1_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box23791_1_gram9_run (by decide +kernel)

def box23791_1_gram3 : Tree 12 := .split 1 0x7395 1 2 (78204874920813) box23791_1_gram4 box23791_1_gram9
private theorem box23791_1_gram3_checked : box23791_1_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_1_gram3_run box23791_1_gram3_left_eq box23791_1_gram3_right_eq box23791_1_gram4_checked box23791_1_gram9_checked

def box23791_1_gram1 : Tree 12 := .split 4 0x9753213073203210 0 7 (70509605231009) box23791_1_gram2 box23791_1_gram3
private theorem box23791_1_gram1_checked : box23791_1_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_1_gram1_run box23791_1_gram1_left_eq box23791_1_gram1_right_eq box23791_1_gram2_checked box23791_1_gram3_checked

private def box23791_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram0_right.bind (run row23791Orientation.signs 4 0x2130321021303210))).map Grid.toRows)
private def box23791_1_gram10_run0 : Option (Grid 12) := box23791_1_gram10_run0Rows.map Grid.ofRows
private theorem box23791_1_gram10_run0_eq : (box23791_1_gram0_right.bind (run row23791Orientation.signs 4 0x2130321021303210)) = box23791_1_gram10_run0 := by decide +kernel

private theorem box23791_1_gram10_run : box23791_1_gram0_right.bind (run row23791Orientation.signs 4 0x2130321021303210) = box23791_1_gram10_run0 :=
  box23791_1_gram10_run0_eq

private def box23791_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram10_run0 0 0 0 7 (159775403871063) false).map Grid.toRows)
private def box23791_1_gram10_left : Option (Grid 12) := box23791_1_gram10_leftRows.map Grid.ofRows
private theorem box23791_1_gram10_left_eq : splitChild? row23791Orientation.signs box23791_1_gram10_run0 0 0 0 7 (159775403871063) false = box23791_1_gram10_left := by decide +kernel

private def box23791_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram10_run0 0 0 0 7 (159775403871063) true).map Grid.toRows)
private def box23791_1_gram10_right : Option (Grid 12) := box23791_1_gram10_rightRows.map Grid.ofRows
private theorem box23791_1_gram10_right_eq : splitChild? row23791Orientation.signs box23791_1_gram10_run0 0 0 0 7 (159775403871063) true = box23791_1_gram10_right := by decide +kernel

private theorem box23791_1_gram11_run : box23791_1_gram10_left.bind (run row23791Orientation.signs 0 0x0) = box23791_1_gram10_left :=
  run_from_zero row23791Orientation.signs 0 box23791_1_gram10_left

private def box23791_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram10_left 0 0 1 2 (78204874920813) false).map Grid.toRows)
private def box23791_1_gram11_left : Option (Grid 12) := box23791_1_gram11_leftRows.map Grid.ofRows
private theorem box23791_1_gram11_left_eq : splitChild? row23791Orientation.signs box23791_1_gram10_left 0 0 1 2 (78204874920813) false = box23791_1_gram11_left := by decide +kernel

private def box23791_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram10_left 0 0 1 2 (78204874920813) true).map Grid.toRows)
private def box23791_1_gram11_right : Option (Grid 12) := box23791_1_gram11_rightRows.map Grid.ofRows
private theorem box23791_1_gram11_right_eq : splitChild? row23791Orientation.signs box23791_1_gram10_left 0 0 1 2 (78204874920813) true = box23791_1_gram11_right := by decide +kernel

private def box23791_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram11_left.bind (run row23791Orientation.signs 32 0xb382813254818261b28787328532813264818261643281328261b18463528432813282617351712032102160615260528132826187215021216071206052813250212160605276818261502173207120612042103210))).map Grid.toRows)
private def box23791_1_gram12_run0 : Option (Grid 12) := box23791_1_gram12_run0Rows.map Grid.ofRows
private theorem box23791_1_gram12_run0_eq : (box23791_1_gram11_left.bind (run row23791Orientation.signs 32 0xb382813254818261b28787328532813264818261643281328261b18463528432813282617351712032102160615260528132826187215021216071206052813250212160605276818261502173207120612042103210)) = box23791_1_gram12_run0 := by decide +kernel

private def box23791_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram12_run0.bind (run row23791Orientation.signs 11 0xb382813254818261b287873285328132648182616432))).map Grid.toRows)
private def box23791_1_gram12_run32 : Option (Grid 12) := box23791_1_gram12_run32Rows.map Grid.ofRows
private theorem box23791_1_gram12_run32_eq : (box23791_1_gram12_run0.bind (run row23791Orientation.signs 11 0xb382813254818261b287873285328132648182616432)) = box23791_1_gram12_run32 := by decide +kernel

private theorem box23791_1_gram12_run : box23791_1_gram11_left.bind (run row23791Orientation.signs 43 0xb382813254818261b28787328532813264818261643281328261b18463528432813282617351712032102160615260528132826187215021216071206052813250212160605276818261502173207120612042103210) = box23791_1_gram12_run32 :=
  run_from_eq row23791Orientation.signs 32 11 0xb382813254818261b28787328532813264818261643281328261b18463528432813282617351712032102160615260528132826187215021216071206052813250212160605276818261502173207120612042103210 box23791_1_gram12_run0_eq (box23791_1_gram12_run32_eq)

private def box23791_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram12_run32 0 0 0 7 (137399728330405) false).map Grid.toRows)
private def box23791_1_gram12_left : Option (Grid 12) := box23791_1_gram12_leftRows.map Grid.ofRows
private theorem box23791_1_gram12_left_eq : splitChild? row23791Orientation.signs box23791_1_gram12_run32 0 0 0 7 (137399728330405) false = box23791_1_gram12_left := by decide +kernel

private def box23791_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram12_run32 0 0 0 7 (137399728330405) true).map Grid.toRows)
private def box23791_1_gram12_right : Option (Grid 12) := box23791_1_gram12_rightRows.map Grid.ofRows
private theorem box23791_1_gram12_right_eq : splitChild? row23791Orientation.signs box23791_1_gram12_run32 0 0 0 7 (137399728330405) true = box23791_1_gram12_right := by decide +kernel

private def box23791_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram12_left.bind (run row23791Orientation.signs 22 0x7610617571b4b184b18284b1b2717451762171b4b184b18284b1b273b382b182b27375327351746076207120))).map Grid.toRows)
private def box23791_1_gram13_run0 : Option (Grid 12) := box23791_1_gram13_run0Rows.map Grid.ofRows
private theorem box23791_1_gram13_run0_eq : (box23791_1_gram12_left.bind (run row23791Orientation.signs 22 0x7610617571b4b184b18284b1b2717451762171b4b184b18284b1b273b382b182b27375327351746076207120)) = box23791_1_gram13_run0 := by decide +kernel

private theorem box23791_1_gram13_run : box23791_1_gram12_left.bind (run row23791Orientation.signs 22 0x7610617571b4b184b18284b1b2717451762171b4b184b18284b1b273b382b182b27375327351746076207120) = box23791_1_gram13_run0 :=
  box23791_1_gram13_run0_eq

def box23791_1_gram13 : Tree 12 := .close 22 0x7610617571b4b184b18284b1b2717451762171b4b184b18284b1b273b382b182b27375327351746076207120
private theorem box23791_1_gram13_checked : box23791_1_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box23791_1_gram13_run (by decide +kernel)

private def box23791_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram12_right.bind (run row23791Orientation.signs 23 0xb382b372b281b271732171b4b18484b2b18284b1b2717351716042b771b4b182b2717460b2737621716076207320))).map Grid.toRows)
private def box23791_1_gram14_run0 : Option (Grid 12) := box23791_1_gram14_run0Rows.map Grid.ofRows
private theorem box23791_1_gram14_run0_eq : (box23791_1_gram12_right.bind (run row23791Orientation.signs 23 0xb382b372b281b271732171b4b18484b2b18284b1b2717351716042b771b4b182b2717460b2737621716076207320)) = box23791_1_gram14_run0 := by decide +kernel

private theorem box23791_1_gram14_run : box23791_1_gram12_right.bind (run row23791Orientation.signs 23 0xb382b372b281b271732171b4b18484b2b18284b1b2717351716042b771b4b182b2717460b2737621716076207320) = box23791_1_gram14_run0 :=
  box23791_1_gram14_run0_eq

def box23791_1_gram14 : Tree 12 := .close 23 0xb382b372b281b271732171b4b18484b2b18284b1b2717351716042b771b4b182b2717460b2737621716076207320
private theorem box23791_1_gram14_checked : box23791_1_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box23791_1_gram14_run (by decide +kernel)

def box23791_1_gram12 : Tree 12 := .split 43 0xb382813254818261b28787328532813264818261643281328261b18463528432813282617351712032102160615260528132826187215021216071206052813250212160605276818261502173207120612042103210 0 7 (137399728330405) box23791_1_gram13 box23791_1_gram14
private theorem box23791_1_gram12_checked : box23791_1_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box23791_1_gram12_run box23791_1_gram12_left_eq box23791_1_gram12_right_eq box23791_1_gram13_checked box23791_1_gram14_checked

private def box23791_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram11_right.bind (run row23791Orientation.signs 32 0x71b4b1647482b18287b184b1b681648142818261649094807480b184b273986387b284b2b382b1828132803284b16481826180617120321042b7b184b273b382b1826352615260528132b273b38282614251732154902130732071203210b2876152813287215021213071203210))).map Grid.toRows)
private def box23791_1_gram15_run0 : Option (Grid 12) := box23791_1_gram15_run0Rows.map Grid.ofRows
private theorem box23791_1_gram15_run0_eq : (box23791_1_gram11_right.bind (run row23791Orientation.signs 32 0x71b4b1647482b18287b184b1b681648142818261649094807480b184b273986387b284b2b382b1828132803284b16481826180617120321042b7b184b273b382b1826352615260528132b273b38282614251732154902130732071203210b2876152813287215021213071203210)) = box23791_1_gram15_run0 := by decide +kernel

private def box23791_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram15_run0.bind (run row23791Orientation.signs 23 0x71b4b1647482b18287b184b1b681648142818261649094807480b184b273986387b284b2b382b1828132803284b1))).map Grid.toRows)
private def box23791_1_gram15_run32 : Option (Grid 12) := box23791_1_gram15_run32Rows.map Grid.ofRows
private theorem box23791_1_gram15_run32_eq : (box23791_1_gram15_run0.bind (run row23791Orientation.signs 23 0x71b4b1647482b18287b184b1b681648142818261649094807480b184b273986387b284b2b382b1828132803284b1)) = box23791_1_gram15_run32 := by decide +kernel

private theorem box23791_1_gram15_run : box23791_1_gram11_right.bind (run row23791Orientation.signs 55 0x71b4b1647482b18287b184b1b681648142818261649094807480b184b273986387b284b2b382b1828132803284b16481826180617120321042b7b184b273b382b1826352615260528132b273b38282614251732154902130732071203210b2876152813287215021213071203210) = box23791_1_gram15_run32 :=
  run_from_eq row23791Orientation.signs 32 23 0x71b4b1647482b18287b184b1b681648142818261649094807480b184b273986387b284b2b382b1828132803284b16481826180617120321042b7b184b273b382b1826352615260528132b273b38282614251732154902130732071203210b2876152813287215021213071203210 box23791_1_gram15_run0_eq (box23791_1_gram15_run32_eq)

def box23791_1_gram15 : Tree 12 := .close 55 0x71b4b1647482b18287b184b1b681648142818261649094807480b184b273986387b284b2b382b1828132803284b16481826180617120321042b7b184b273b382b1826352615260528132b273b38282614251732154902130732071203210b2876152813287215021213071203210
private theorem box23791_1_gram15_checked : box23791_1_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box23791_1_gram15_run (by decide +kernel)

def box23791_1_gram11 : Tree 12 := .split 0 0x0 1 2 (78204874920813) box23791_1_gram12 box23791_1_gram15
private theorem box23791_1_gram11_checked : box23791_1_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box23791_1_gram11_run box23791_1_gram11_left_eq box23791_1_gram11_right_eq box23791_1_gram12_checked box23791_1_gram15_checked

private theorem box23791_1_gram16_run : box23791_1_gram10_right.bind (run row23791Orientation.signs 0 0x0) = box23791_1_gram10_right :=
  run_from_zero row23791Orientation.signs 0 box23791_1_gram10_right

private def box23791_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram10_right 0 0 1 2 (78204874920813) false).map Grid.toRows)
private def box23791_1_gram16_left : Option (Grid 12) := box23791_1_gram16_leftRows.map Grid.ofRows
private theorem box23791_1_gram16_left_eq : splitChild? row23791Orientation.signs box23791_1_gram10_right 0 0 1 2 (78204874920813) false = box23791_1_gram16_left := by decide +kernel

private def box23791_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_1_gram10_right 0 0 1 2 (78204874920813) true).map Grid.toRows)
private def box23791_1_gram16_right : Option (Grid 12) := box23791_1_gram16_rightRows.map Grid.ofRows
private theorem box23791_1_gram16_right_eq : splitChild? row23791Orientation.signs box23791_1_gram10_right 0 0 1 2 (78204874920813) true = box23791_1_gram16_right := by decide +kernel

private def box23791_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram16_left.bind (run row23791Orientation.signs 32 0xb283b24343b2b382b372b2814281b2717321432182b742b7b18484b2b2814281b27182617460716042b7b18484b2b182813284b16481b2814281b271826187217621746042b7b184b1826432813284b16481b271b1826352b271826171603210b184b182813284b1b27182617621b18261528132b2718261716021603210b287b18461526052843281328261872176215021716021606052813282617621502173207120612042103210))).map Grid.toRows)
private def box23791_1_gram17_run0 : Option (Grid 12) := box23791_1_gram17_run0Rows.map Grid.ofRows
private theorem box23791_1_gram17_run0_eq : (box23791_1_gram16_left.bind (run row23791Orientation.signs 32 0xb283b24343b2b382b372b2814281b2717321432182b742b7b18484b2b2814281b27182617460716042b7b18484b2b182813284b16481b2814281b271826187217621746042b7b184b1826432813284b16481b271b1826352b271826171603210b184b182813284b1b27182617621b18261528132b2718261716021603210b287b18461526052843281328261872176215021716021606052813282617621502173207120612042103210)) = box23791_1_gram17_run0 := by decide +kernel

private def box23791_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram17_run0.bind (run row23791Orientation.signs 32 0xb283b24343b2b382b372b2814281b2717321432182b742b7b18484b2b2814281b27182617460716042b7b18484b2b182813284b16481b2814281b271826187217621746042b7b184b1826432813284b16481b271b1826352b271826171603210b184b182813284b1b271))).map Grid.toRows)
private def box23791_1_gram17_run32 : Option (Grid 12) := box23791_1_gram17_run32Rows.map Grid.ofRows
private theorem box23791_1_gram17_run32_eq : (box23791_1_gram17_run0.bind (run row23791Orientation.signs 32 0xb283b24343b2b382b372b2814281b2717321432182b742b7b18484b2b2814281b27182617460716042b7b18484b2b182813284b16481b2814281b271826187217621746042b7b184b1826432813284b16481b271b1826352b271826171603210b184b182813284b1b271)) = box23791_1_gram17_run32 := by decide +kernel

private def box23791_1_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram17_run32.bind (run row23791Orientation.signs 21 0xb283b24343b2b382b372b2814281b2717321432182b742b7b18484b2b2814281b27182617460716042b7))).map Grid.toRows)
private def box23791_1_gram17_run64 : Option (Grid 12) := box23791_1_gram17_run64Rows.map Grid.ofRows
private theorem box23791_1_gram17_run64_eq : (box23791_1_gram17_run32.bind (run row23791Orientation.signs 21 0xb283b24343b2b382b372b2814281b2717321432182b742b7b18484b2b2814281b27182617460716042b7)) = box23791_1_gram17_run64 := by decide +kernel

private theorem box23791_1_gram17_run : box23791_1_gram16_left.bind (run row23791Orientation.signs 85 0xb283b24343b2b382b372b2814281b2717321432182b742b7b18484b2b2814281b27182617460716042b7b18484b2b182813284b16481b2814281b271826187217621746042b7b184b1826432813284b16481b271b1826352b271826171603210b184b182813284b1b27182617621b18261528132b2718261716021603210b287b18461526052843281328261872176215021716021606052813282617621502173207120612042103210) = box23791_1_gram17_run64 :=
  run_from_eq row23791Orientation.signs 32 53 0xb283b24343b2b382b372b2814281b2717321432182b742b7b18484b2b2814281b27182617460716042b7b18484b2b182813284b16481b2814281b271826187217621746042b7b184b1826432813284b16481b271b1826352b271826171603210b184b182813284b1b27182617621b18261528132b2718261716021603210b287b18461526052843281328261872176215021716021606052813282617621502173207120612042103210 box23791_1_gram17_run0_eq (run_from_eq row23791Orientation.signs 32 21 0xb283b24343b2b382b372b2814281b2717321432182b742b7b18484b2b2814281b27182617460716042b7b18484b2b182813284b16481b2814281b271826187217621746042b7b184b1826432813284b16481b271b1826352b271826171603210b184b182813284b1b271 box23791_1_gram17_run32_eq (box23791_1_gram17_run64_eq))

def box23791_1_gram17 : Tree 12 := .close 85 0xb283b24343b2b382b372b2814281b2717321432182b742b7b18484b2b2814281b27182617460716042b7b18484b2b182813284b16481b2814281b271826187217621746042b7b184b1826432813284b16481b271b1826352b271826171603210b184b182813284b1b27182617621b18261528132b2718261716021603210b287b18461526052843281328261872176215021716021606052813282617621502173207120612042103210
private theorem box23791_1_gram17_checked : box23791_1_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box23791_1_gram17_run (by decide +kernel)

private def box23791_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram16_right.bind (run row23791Orientation.signs 32 0xb681b671762121307120321071b821b8b164b273b3827382b18261528132b6816481b28187618261762164909480213071203210b184b273986387b284b2b38273826352615260528132803284b182618061425150212130321042b7b184b27387b2b382b182615260528132648154818261732153215021213071203210b273b38261528532813282617321213071203210b287615287328132872173212130732071203210))).map Grid.toRows)
private def box23791_1_gram18_run0 : Option (Grid 12) := box23791_1_gram18_run0Rows.map Grid.ofRows
private theorem box23791_1_gram18_run0_eq : (box23791_1_gram16_right.bind (run row23791Orientation.signs 32 0xb681b671762121307120321071b821b8b164b273b3827382b18261528132b6816481b28187618261762164909480213071203210b184b273986387b284b2b38273826352615260528132803284b182618061425150212130321042b7b184b27387b2b382b182615260528132648154818261732153215021213071203210b273b38261528532813282617321213071203210b287615287328132872173212130732071203210)) = box23791_1_gram18_run0 := by decide +kernel

private def box23791_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram18_run0.bind (run row23791Orientation.signs 32 0xb681b671762121307120321071b821b8b164b273b3827382b18261528132b6816481b28187618261762164909480213071203210b184b273986387b284b2b38273826352615260528132803284b182618061425150212130321042b7b184b27387b2b382b182))).map Grid.toRows)
private def box23791_1_gram18_run32 : Option (Grid 12) := box23791_1_gram18_run32Rows.map Grid.ofRows
private theorem box23791_1_gram18_run32_eq : (box23791_1_gram18_run0.bind (run row23791Orientation.signs 32 0xb681b671762121307120321071b821b8b164b273b3827382b18261528132b6816481b28187618261762164909480213071203210b184b273986387b284b2b38273826352615260528132803284b182618061425150212130321042b7b184b27387b2b382b182)) = box23791_1_gram18_run32 := by decide +kernel

private def box23791_1_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_1_gram18_run32.bind (run row23791Orientation.signs 19 0xb681b671762121307120321071b821b8b164b273b3827382b18261528132b6816481b2818761))).map Grid.toRows)
private def box23791_1_gram18_run64 : Option (Grid 12) := box23791_1_gram18_run64Rows.map Grid.ofRows
private theorem box23791_1_gram18_run64_eq : (box23791_1_gram18_run32.bind (run row23791Orientation.signs 19 0xb681b671762121307120321071b821b8b164b273b3827382b18261528132b6816481b2818761)) = box23791_1_gram18_run64 := by decide +kernel

private theorem box23791_1_gram18_run : box23791_1_gram16_right.bind (run row23791Orientation.signs 83 0xb681b671762121307120321071b821b8b164b273b3827382b18261528132b6816481b28187618261762164909480213071203210b184b273986387b284b2b38273826352615260528132803284b182618061425150212130321042b7b184b27387b2b382b182615260528132648154818261732153215021213071203210b273b38261528532813282617321213071203210b287615287328132872173212130732071203210) = box23791_1_gram18_run64 :=
  run_from_eq row23791Orientation.signs 32 51 0xb681b671762121307120321071b821b8b164b273b3827382b18261528132b6816481b28187618261762164909480213071203210b184b273986387b284b2b38273826352615260528132803284b182618061425150212130321042b7b184b27387b2b382b182615260528132648154818261732153215021213071203210b273b38261528532813282617321213071203210b287615287328132872173212130732071203210 box23791_1_gram18_run0_eq (run_from_eq row23791Orientation.signs 32 19 0xb681b671762121307120321071b821b8b164b273b3827382b18261528132b6816481b28187618261762164909480213071203210b184b273986387b284b2b38273826352615260528132803284b182618061425150212130321042b7b184b27387b2b382b182 box23791_1_gram18_run32_eq (box23791_1_gram18_run64_eq))

def box23791_1_gram18 : Tree 12 := .close 83 0xb681b671762121307120321071b821b8b164b273b3827382b18261528132b6816481b28187618261762164909480213071203210b184b273986387b284b2b38273826352615260528132803284b182618061425150212130321042b7b184b27387b2b382b182615260528132648154818261732153215021213071203210b273b38261528532813282617321213071203210b287615287328132872173212130732071203210
private theorem box23791_1_gram18_checked : box23791_1_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box23791_1_gram18_run (by decide +kernel)

def box23791_1_gram16 : Tree 12 := .split 0 0x0 1 2 (78204874920813) box23791_1_gram17 box23791_1_gram18
private theorem box23791_1_gram16_checked : box23791_1_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box23791_1_gram16_run box23791_1_gram16_left_eq box23791_1_gram16_right_eq box23791_1_gram17_checked box23791_1_gram18_checked

def box23791_1_gram10 : Tree 12 := .split 4 0x2130321021303210 0 7 (159775403871063) box23791_1_gram11 box23791_1_gram16
private theorem box23791_1_gram10_checked : box23791_1_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_1_gram10_run box23791_1_gram10_left_eq box23791_1_gram10_right_eq box23791_1_gram11_checked box23791_1_gram16_checked

def box23791_1_gram0 : Tree 12 := .split 6 0x213032107382216021303210 0 7 (115024052789747) box23791_1_gram1 box23791_1_gram10
private theorem box23791_1_gram0_checked : box23791_1_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_1_start = true :=
  Tree.checkToFrom_split_eq box23791_1_gram0_run box23791_1_gram0_left_eq box23791_1_gram0_right_eq box23791_1_gram1_checked box23791_1_gram10_checked

def box23791_1 : CoherenceTree 12 := .box box23791_1_gram0

theorem box23791_1_checked : box23791_1.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box23791_1_gram0)
    box23791_1_start_eq box23791_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
