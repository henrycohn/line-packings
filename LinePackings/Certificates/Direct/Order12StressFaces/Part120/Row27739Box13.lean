module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27739_13_start : Option (Grid 12) := box27739_13_startRows.map Grid.ofRows
private theorem box27739_13_start_eq : (some (angleStart row27739Pattern row27739Cuts (208590549928640, 208959985835573))) = box27739_13_start := by decide +kernel

private def box27739_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_start.bind (run row27739Orientation.signs 8 0x321021505021b1848571847143718541))).map Grid.toRows)
private def box27739_13_gram0_run0 : Option (Grid 12) := box27739_13_gram0_run0Rows.map Grid.ofRows
private theorem box27739_13_gram0_run0_eq : (box27739_13_start.bind (run row27739Orientation.signs 8 0x321021505021b1848571847143718541)) = box27739_13_gram0_run0 := by decide +kernel

private theorem box27739_13_gram0_run : box27739_13_start.bind (run row27739Orientation.signs 8 0x321021505021b1848571847143718541) = box27739_13_gram0_run0 :=
  box27739_13_gram0_run0_eq

private def box27739_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram0_run0 0 0 0 7 (94216566905445) false).map Grid.toRows)
private def box27739_13_gram0_left : Option (Grid 12) := box27739_13_gram0_leftRows.map Grid.ofRows
private theorem box27739_13_gram0_left_eq : splitChild? row27739Orientation.signs box27739_13_gram0_run0 0 0 0 7 (94216566905445) false = box27739_13_gram0_left := by decide +kernel

private def box27739_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram0_run0 0 0 0 7 (94216566905445) true).map Grid.toRows)
private def box27739_13_gram0_right : Option (Grid 12) := box27739_13_gram0_rightRows.map Grid.ofRows
private theorem box27739_13_gram0_right_eq : splitChild? row27739Orientation.signs box27739_13_gram0_run0 0 0 0 7 (94216566905445) true = box27739_13_gram0_right := by decide +kernel

private def box27739_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram0_left.bind (run row27739Orientation.signs 32 0x6497b296b284b0848073645392539053b64243718271427140515021327043509740954021307320731053103210b296b2846493645392539053b643b281437182714271705140515021b29032704350b1402130731053103210b397b094b084b0838073765370514051502132702170731042517051502121305071327073103210b3975074705440717051502121305074407132707310))).map Grid.toRows)
private def box27739_13_gram1_run0 : Option (Grid 12) := box27739_13_gram1_run0Rows.map Grid.ofRows
private theorem box27739_13_gram1_run0_eq : (box27739_13_gram0_left.bind (run row27739Orientation.signs 32 0x6497b296b284b0848073645392539053b64243718271427140515021327043509740954021307320731053103210b296b2846493645392539053b643b281437182714271705140515021b29032704350b1402130731053103210b397b094b084b0838073765370514051502132702170731042517051502121305071327073103210b3975074705440717051502121305074407132707310)) = box27739_13_gram1_run0 := by decide +kernel

private def box27739_13_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram1_run0.bind (run row27739Orientation.signs 32 0x6497b296b284b0848073645392539053b64243718271427140515021327043509740954021307320731053103210b296b2846493645392539053b643b281437182714271705140515021b29032704350b140213073105310))).map Grid.toRows)
private def box27739_13_gram1_run32 : Option (Grid 12) := box27739_13_gram1_run32Rows.map Grid.ofRows
private theorem box27739_13_gram1_run32_eq : (box27739_13_gram1_run0.bind (run row27739Orientation.signs 32 0x6497b296b284b0848073645392539053b64243718271427140515021327043509740954021307320731053103210b296b2846493645392539053b643b281437182714271705140515021b29032704350b140213073105310)) = box27739_13_gram1_run32 := by decide +kernel

private def box27739_13_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram1_run32.bind (run row27739Orientation.signs 12 0x6497b296b284b0848073645392539053b642437182714271))).map Grid.toRows)
private def box27739_13_gram1_run64 : Option (Grid 12) := box27739_13_gram1_run64Rows.map Grid.ofRows
private theorem box27739_13_gram1_run64_eq : (box27739_13_gram1_run32.bind (run row27739Orientation.signs 12 0x6497b296b284b0848073645392539053b642437182714271)) = box27739_13_gram1_run64 := by decide +kernel

private theorem box27739_13_gram1_run : box27739_13_gram0_left.bind (run row27739Orientation.signs 76 0x6497b296b284b0848073645392539053b64243718271427140515021327043509740954021307320731053103210b296b2846493645392539053b643b281437182714271705140515021b29032704350b1402130731053103210b397b094b084b0838073765370514051502132702170731042517051502121305071327073103210b3975074705440717051502121305074407132707310) = box27739_13_gram1_run64 :=
  run_from_eq row27739Orientation.signs 32 44 0x6497b296b284b0848073645392539053b64243718271427140515021327043509740954021307320731053103210b296b2846493645392539053b643b281437182714271705140515021b29032704350b1402130731053103210b397b094b084b0838073765370514051502132702170731042517051502121305071327073103210b3975074705440717051502121305074407132707310 box27739_13_gram1_run0_eq (run_from_eq row27739Orientation.signs 32 12 0x6497b296b284b0848073645392539053b64243718271427140515021327043509740954021307320731053103210b296b2846493645392539053b643b281437182714271705140515021b29032704350b140213073105310 box27739_13_gram1_run32_eq (box27739_13_gram1_run64_eq))

private def box27739_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram1_run64 0 0 0 7 (80893902118203) false).map Grid.toRows)
private def box27739_13_gram1_left : Option (Grid 12) := box27739_13_gram1_leftRows.map Grid.ofRows
private theorem box27739_13_gram1_left_eq : splitChild? row27739Orientation.signs box27739_13_gram1_run64 0 0 0 7 (80893902118203) false = box27739_13_gram1_left := by decide +kernel

private def box27739_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram1_run64 0 0 0 7 (80893902118203) true).map Grid.toRows)
private def box27739_13_gram1_right : Option (Grid 12) := box27739_13_gram1_rightRows.map Grid.ofRows
private theorem box27739_13_gram1_right_eq : splitChild? row27739Orientation.signs box27739_13_gram1_run64 0 0 0 7 (80893902118203) true = box27739_13_gram1_right := by decide +kernel

private def box27739_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram1_left.bind (run row27739Orientation.signs 4 0x7031732073103210))).map Grid.toRows)
private def box27739_13_gram2_run0 : Option (Grid 12) := box27739_13_gram2_run0Rows.map Grid.ofRows
private theorem box27739_13_gram2_run0_eq : (box27739_13_gram1_left.bind (run row27739Orientation.signs 4 0x7031732073103210)) = box27739_13_gram2_run0 := by decide +kernel

private theorem box27739_13_gram2_run : box27739_13_gram1_left.bind (run row27739Orientation.signs 4 0x7031732073103210) = box27739_13_gram2_run0 :=
  box27739_13_gram2_run0_eq

def box27739_13_gram2 : Tree 12 := .close 4 0x7031732073103210
private theorem box27739_13_gram2_checked : box27739_13_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box27739_13_gram2_run (by decide +kernel)

private def box27739_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram1_right.bind (run row27739Orientation.signs 32 0xb182b152813282b1b28182713210b296b184b5939253b352b152b1328132847182715271b62195402130531032106197b296b384b284b59382739253905391436152b642813243718271527142715071407132702170435097409540b140731053103210))).map Grid.toRows)
private def box27739_13_gram3_run0 : Option (Grid 12) := box27739_13_gram3_run0Rows.map Grid.ofRows
private theorem box27739_13_gram3_run0_eq : (box27739_13_gram1_right.bind (run row27739Orientation.signs 32 0xb182b152813282b1b28182713210b296b184b5939253b352b152b1328132847182715271b62195402130531032106197b296b384b284b59382739253905391436152b642813243718271527142715071407132702170435097409540b140731053103210)) = box27739_13_gram3_run0 := by decide +kernel

private def box27739_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram3_run0.bind (run row27739Orientation.signs 18 0xb182b152813282b1b28182713210b296b184b5939253b352b152b1328132847182715271))).map Grid.toRows)
private def box27739_13_gram3_run32 : Option (Grid 12) := box27739_13_gram3_run32Rows.map Grid.ofRows
private theorem box27739_13_gram3_run32_eq : (box27739_13_gram3_run0.bind (run row27739Orientation.signs 18 0xb182b152813282b1b28182713210b296b184b5939253b352b152b1328132847182715271)) = box27739_13_gram3_run32 := by decide +kernel

private theorem box27739_13_gram3_run : box27739_13_gram1_right.bind (run row27739Orientation.signs 50 0xb182b152813282b1b28182713210b296b184b5939253b352b152b1328132847182715271b62195402130531032106197b296b384b284b59382739253905391436152b642813243718271527142715071407132702170435097409540b140731053103210) = box27739_13_gram3_run32 :=
  run_from_eq row27739Orientation.signs 32 18 0xb182b152813282b1b28182713210b296b184b5939253b352b152b1328132847182715271b62195402130531032106197b296b384b284b59382739253905391436152b642813243718271527142715071407132702170435097409540b140731053103210 box27739_13_gram3_run0_eq (box27739_13_gram3_run32_eq)

def box27739_13_gram3 : Tree 12 := .close 50 0xb182b152813282b1b28182713210b296b184b5939253b352b152b1328132847182715271b62195402130531032106197b296b384b284b59382739253905391436152b642813243718271527142715071407132702170435097409540b140731053103210
private theorem box27739_13_gram3_checked : box27739_13_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27739_13_gram3_run (by decide +kernel)

def box27739_13_gram1 : Tree 12 := .split 76 0x6497b296b284b0848073645392539053b64243718271427140515021327043509740954021307320731053103210b296b2846493645392539053b643b281437182714271705140515021b29032704350b1402130731053103210b397b094b084b0838073765370514051502132702170731042517051502121305071327073103210b3975074705440717051502121305074407132707310 0 7 (80893902118203) box27739_13_gram2 box27739_13_gram3
private theorem box27739_13_gram1_checked : box27739_13_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27739_13_gram1_run box27739_13_gram1_left_eq box27739_13_gram1_right_eq box27739_13_gram2_checked box27739_13_gram3_checked

private def box27739_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram0_right.bind (run row27739Orientation.signs 6 0x705476534031435080715071))).map Grid.toRows)
private def box27739_13_gram4_run0 : Option (Grid 12) := box27739_13_gram4_run0Rows.map Grid.ofRows
private theorem box27739_13_gram4_run0_eq : (box27739_13_gram0_right.bind (run row27739Orientation.signs 6 0x705476534031435080715071)) = box27739_13_gram4_run0 := by decide +kernel

private theorem box27739_13_gram4_run : box27739_13_gram0_right.bind (run row27739Orientation.signs 6 0x705476534031435080715071) = box27739_13_gram4_run0 :=
  box27739_13_gram4_run0_eq

private def box27739_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram4_run0 0 0 0 7 (126630847582903) false).map Grid.toRows)
private def box27739_13_gram4_left : Option (Grid 12) := box27739_13_gram4_leftRows.map Grid.ofRows
private theorem box27739_13_gram4_left_eq : splitChild? row27739Orientation.signs box27739_13_gram4_run0 0 0 0 7 (126630847582903) false = box27739_13_gram4_left := by decide +kernel

private def box27739_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram4_run0 0 0 0 7 (126630847582903) true).map Grid.toRows)
private def box27739_13_gram4_right : Option (Grid 12) := box27739_13_gram4_rightRows.map Grid.ofRows
private theorem box27739_13_gram4_right_eq : splitChild? row27739Orientation.signs box27739_13_gram4_run0 0 0 0 7 (126630847582903) true = box27739_13_gram4_right := by decide +kernel

private theorem box27739_13_gram5_run : box27739_13_gram4_left.bind (run row27739Orientation.signs 0 0x0) = box27739_13_gram4_left :=
  run_from_zero row27739Orientation.signs 0 box27739_13_gram4_left

private def box27739_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram4_left 0 0 0 7 (110423707244174) false).map Grid.toRows)
private def box27739_13_gram5_left : Option (Grid 12) := box27739_13_gram5_leftRows.map Grid.ofRows
private theorem box27739_13_gram5_left_eq : splitChild? row27739Orientation.signs box27739_13_gram4_left 0 0 0 7 (110423707244174) false = box27739_13_gram5_left := by decide +kernel

private def box27739_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram4_left 0 0 0 7 (110423707244174) true).map Grid.toRows)
private def box27739_13_gram5_right : Option (Grid 12) := box27739_13_gram5_rightRows.map Grid.ofRows
private theorem box27739_13_gram5_right_eq : splitChild? row27739Orientation.signs box27739_13_gram4_left 0 0 0 7 (110423707244174) true = box27739_13_gram5_right := by decide +kernel

private def box27739_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram5_left.bind (run row27739Orientation.signs 32 0x86b961979053b64298409540b2969174915492539053b64297409540b296b642b296b3846493645392539053b6424350954053103210b296b695b2849253905364526152b28182715271427150715341b290b17021704350b54095402130b08450746493b0838073425390534371407132707310))).map Grid.toRows)
private def box27739_13_gram6_run0 : Option (Grid 12) := box27739_13_gram6_run0Rows.map Grid.ofRows
private theorem box27739_13_gram6_run0_eq : (box27739_13_gram5_left.bind (run row27739Orientation.signs 32 0x86b961979053b64298409540b2969174915492539053b64297409540b296b642b296b3846493645392539053b6424350954053103210b296b695b2849253905364526152b28182715271427150715341b290b17021704350b54095402130b08450746493b0838073425390534371407132707310)) = box27739_13_gram6_run0 := by decide +kernel

private def box27739_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram6_run0.bind (run row27739Orientation.signs 26 0x86b961979053b64298409540b2969174915492539053b64297409540b296b642b296b3846493645392539053b642435095405310))).map Grid.toRows)
private def box27739_13_gram6_run32 : Option (Grid 12) := box27739_13_gram6_run32Rows.map Grid.ofRows
private theorem box27739_13_gram6_run32_eq : (box27739_13_gram6_run0.bind (run row27739Orientation.signs 26 0x86b961979053b64298409540b2969174915492539053b64297409540b296b642b296b3846493645392539053b642435095405310)) = box27739_13_gram6_run32 := by decide +kernel

private theorem box27739_13_gram6_run : box27739_13_gram5_left.bind (run row27739Orientation.signs 58 0x86b961979053b64298409540b2969174915492539053b64297409540b296b642b296b3846493645392539053b6424350954053103210b296b695b2849253905364526152b28182715271427150715341b290b17021704350b54095402130b08450746493b0838073425390534371407132707310) = box27739_13_gram6_run32 :=
  run_from_eq row27739Orientation.signs 32 26 0x86b961979053b64298409540b2969174915492539053b64297409540b296b642b296b3846493645392539053b6424350954053103210b296b695b2849253905364526152b28182715271427150715341b290b17021704350b54095402130b08450746493b0838073425390534371407132707310 box27739_13_gram6_run0_eq (box27739_13_gram6_run32_eq)

private def box27739_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram6_run32 0 0 0 7 (102320137074809) false).map Grid.toRows)
private def box27739_13_gram6_left : Option (Grid 12) := box27739_13_gram6_leftRows.map Grid.ofRows
private theorem box27739_13_gram6_left_eq : splitChild? row27739Orientation.signs box27739_13_gram6_run32 0 0 0 7 (102320137074809) false = box27739_13_gram6_left := by decide +kernel

private def box27739_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram6_run32 0 0 0 7 (102320137074809) true).map Grid.toRows)
private def box27739_13_gram6_right : Option (Grid 12) := box27739_13_gram6_rightRows.map Grid.ofRows
private theorem box27739_13_gram6_right_eq : splitChild? row27739Orientation.signs box27739_13_gram6_run32 0 0 0 7 (102320137074809) true = box27739_13_gram6_right := by decide +kernel

private def box27739_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram6_left.bind (run row27739Orientation.signs 19 0xb48282b1b281847182708130b296b184b193817380739253b642537152714271327021707310))).map Grid.toRows)
private def box27739_13_gram7_run0 : Option (Grid 12) := box27739_13_gram7_run0Rows.map Grid.ofRows
private theorem box27739_13_gram7_run0_eq : (box27739_13_gram6_left.bind (run row27739Orientation.signs 19 0xb48282b1b281847182708130b296b184b193817380739253b642537152714271327021707310)) = box27739_13_gram7_run0 := by decide +kernel

private theorem box27739_13_gram7_run : box27739_13_gram6_left.bind (run row27739Orientation.signs 19 0xb48282b1b281847182708130b296b184b193817380739253b642537152714271327021707310) = box27739_13_gram7_run0 :=
  box27739_13_gram7_run0_eq

def box27739_13_gram7 : Tree 12 := .close 19 0xb48282b1b281847182708130b296b184b193817380739253b642537152714271327021707310
private theorem box27739_13_gram7_checked : box27739_13_gram7.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27739_13_gram7_run (by decide +kernel)

private def box27739_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram6_right.bind (run row27739Orientation.signs 24 0x84b282b1b281847182718130b296b184b68386738173807392537632537152714271807186213270b170217095407310))).map Grid.toRows)
private def box27739_13_gram8_run0 : Option (Grid 12) := box27739_13_gram8_run0Rows.map Grid.ofRows
private theorem box27739_13_gram8_run0_eq : (box27739_13_gram6_right.bind (run row27739Orientation.signs 24 0x84b282b1b281847182718130b296b184b68386738173807392537632537152714271807186213270b170217095407310)) = box27739_13_gram8_run0 := by decide +kernel

private theorem box27739_13_gram8_run : box27739_13_gram6_right.bind (run row27739Orientation.signs 24 0x84b282b1b281847182718130b296b184b68386738173807392537632537152714271807186213270b170217095407310) = box27739_13_gram8_run0 :=
  box27739_13_gram8_run0_eq

def box27739_13_gram8 : Tree 12 := .close 24 0x84b282b1b281847182718130b296b184b68386738173807392537632537152714271807186213270b170217095407310
private theorem box27739_13_gram8_checked : box27739_13_gram8.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27739_13_gram8_run (by decide +kernel)

def box27739_13_gram6 : Tree 12 := .split 58 0x86b961979053b64298409540b2969174915492539053b64297409540b296b642b296b3846493645392539053b6424350954053103210b296b695b2849253905364526152b28182715271427150715341b290b17021704350b54095402130b08450746493b0838073425390534371407132707310 0 7 (102320137074809) box27739_13_gram7 box27739_13_gram8
private theorem box27739_13_gram6_checked : box27739_13_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box27739_13_gram6_run box27739_13_gram6_left_eq box27739_13_gram6_right_eq box27739_13_gram7_checked box27739_13_gram8_checked

private def box27739_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram5_right.bind (run row27739Orientation.signs 12 0xb19395409130b38491539053534140314350954090535071))).map Grid.toRows)
private def box27739_13_gram9_run0 : Option (Grid 12) := box27739_13_gram9_run0Rows.map Grid.ofRows
private theorem box27739_13_gram9_run0_eq : (box27739_13_gram5_right.bind (run row27739Orientation.signs 12 0xb19395409130b38491539053534140314350954090535071)) = box27739_13_gram9_run0 := by decide +kernel

private theorem box27739_13_gram9_run : box27739_13_gram5_right.bind (run row27739Orientation.signs 12 0xb19395409130b38491539053534140314350954090535071) = box27739_13_gram9_run0 :=
  box27739_13_gram9_run0_eq

private def box27739_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram9_run0 0 0 0 7 (118527277413538) false).map Grid.toRows)
private def box27739_13_gram9_left : Option (Grid 12) := box27739_13_gram9_leftRows.map Grid.ofRows
private theorem box27739_13_gram9_left_eq : splitChild? row27739Orientation.signs box27739_13_gram9_run0 0 0 0 7 (118527277413538) false = box27739_13_gram9_left := by decide +kernel

private def box27739_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram9_run0 0 0 0 7 (118527277413538) true).map Grid.toRows)
private def box27739_13_gram9_right : Option (Grid 12) := box27739_13_gram9_rightRows.map Grid.ofRows
private theorem box27739_13_gram9_right_eq : splitChild? row27739Orientation.signs box27739_13_gram9_run0 0 0 0 7 (118527277413538) true = box27739_13_gram9_right := by decide +kernel

private def box27739_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram9_left.bind (run row27739Orientation.signs 32 0x92659253956265bab593b6839253b352534186214350954086b96197b29698759174b59392539053b6426132b281857182715271427150715341647021704350974095402130b296b695b384b1845074b5936493b2838273817392534253905361726072763253714371407132707310))).map Grid.toRows)
private def box27739_13_gram10_run0 : Option (Grid 12) := box27739_13_gram10_run0Rows.map Grid.ofRows
private theorem box27739_13_gram10_run0_eq : (box27739_13_gram9_left.bind (run row27739Orientation.signs 32 0x92659253956265bab593b6839253b352534186214350954086b96197b29698759174b59392539053b6426132b281857182715271427150715341647021704350974095402130b296b695b384b1845074b5936493b2838273817392534253905361726072763253714371407132707310)) = box27739_13_gram10_run0 := by decide +kernel

private def box27739_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram10_run0.bind (run row27739Orientation.signs 24 0x92659253956265bab593b6839253b352534186214350954086b96197b29698759174b59392539053b6426132b2818571))).map Grid.toRows)
private def box27739_13_gram10_run32 : Option (Grid 12) := box27739_13_gram10_run32Rows.map Grid.ofRows
private theorem box27739_13_gram10_run32_eq : (box27739_13_gram10_run0.bind (run row27739Orientation.signs 24 0x92659253956265bab593b6839253b352534186214350954086b96197b29698759174b59392539053b6426132b2818571)) = box27739_13_gram10_run32 := by decide +kernel

private theorem box27739_13_gram10_run : box27739_13_gram9_left.bind (run row27739Orientation.signs 56 0x92659253956265bab593b6839253b352534186214350954086b96197b29698759174b59392539053b6426132b281857182715271427150715341647021704350974095402130b296b695b384b1845074b5936493b2838273817392534253905361726072763253714371407132707310) = box27739_13_gram10_run32 :=
  run_from_eq row27739Orientation.signs 32 24 0x92659253956265bab593b6839253b352534186214350954086b96197b29698759174b59392539053b6426132b281857182715271427150715341647021704350974095402130b296b695b384b1845074b5936493b2838273817392534253905361726072763253714371407132707310 box27739_13_gram10_run0_eq (box27739_13_gram10_run32_eq)

def box27739_13_gram10 : Tree 12 := .close 56 0x92659253956265bab593b6839253b352534186214350954086b96197b29698759174b59392539053b6426132b281857182715271427150715341647021704350974095402130b296b695b384b1845074b5936493b2838273817392534253905361726072763253714371407132707310
private theorem box27739_13_gram10_checked : box27739_13_gram10.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box27739_13_gram10_run (by decide +kernel)

private def box27739_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram9_right.bind (run row27739Orientation.signs 23 0x954065bab695b5939053b781b7409540b193b0839153905365325341504140319540b38443718071507132707310))).map Grid.toRows)
private def box27739_13_gram11_run0 : Option (Grid 12) := box27739_13_gram11_run0Rows.map Grid.ofRows
private theorem box27739_13_gram11_run0_eq : (box27739_13_gram9_right.bind (run row27739Orientation.signs 23 0x954065bab695b5939053b781b7409540b193b0839153905365325341504140319540b38443718071507132707310)) = box27739_13_gram11_run0 := by decide +kernel

private theorem box27739_13_gram11_run : box27739_13_gram9_right.bind (run row27739Orientation.signs 23 0x954065bab695b5939053b781b7409540b193b0839153905365325341504140319540b38443718071507132707310) = box27739_13_gram11_run0 :=
  box27739_13_gram11_run0_eq

private def box27739_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram11_run0 0 0 0 7 (122579062498220) false).map Grid.toRows)
private def box27739_13_gram11_left : Option (Grid 12) := box27739_13_gram11_leftRows.map Grid.ofRows
private theorem box27739_13_gram11_left_eq : splitChild? row27739Orientation.signs box27739_13_gram11_run0 0 0 0 7 (122579062498220) false = box27739_13_gram11_left := by decide +kernel

private def box27739_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_13_gram11_run0 0 0 0 7 (122579062498220) true).map Grid.toRows)
private def box27739_13_gram11_right : Option (Grid 12) := box27739_13_gram11_rightRows.map Grid.ofRows
private theorem box27739_13_gram11_right_eq : splitChild? row27739Orientation.signs box27739_13_gram11_run0 0 0 0 7 (122579062498220) true = box27739_13_gram11_right := by decide +kernel

private def box27739_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram11_left.bind (run row27739Orientation.signs 27 0xb182b162b15261526132b281827152712170213065bab296b6a5b695b593b19365738173617392536153914376325371437132707310))).map Grid.toRows)
private def box27739_13_gram12_run0 : Option (Grid 12) := box27739_13_gram12_run0Rows.map Grid.ofRows
private theorem box27739_13_gram12_run0_eq : (box27739_13_gram11_left.bind (run row27739Orientation.signs 27 0xb182b162b15261526132b281827152712170213065bab296b6a5b695b593b19365738173617392536153914376325371437132707310)) = box27739_13_gram12_run0 := by decide +kernel

private theorem box27739_13_gram12_run : box27739_13_gram11_left.bind (run row27739Orientation.signs 27 0xb182b162b15261526132b281827152712170213065bab296b6a5b695b593b19365738173617392536153914376325371437132707310) = box27739_13_gram12_run0 :=
  box27739_13_gram12_run0_eq

def box27739_13_gram12 : Tree 12 := .close 27 0xb182b162b15261526132b281827152712170213065bab296b6a5b695b593b19365738173617392536153914376325371437132707310
private theorem box27739_13_gram12_checked : box27739_13_gram12.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27739_13_gram12_run (by decide +kernel)

private def box27739_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram11_right.bind (run row27739Orientation.signs 32 0xb186b1768176b6a586a56175a8b4b593b193765391536532867153418621b490954065bab6956175b384b0849174867365735273617321736153905391437632437182718071507140718270327097407310))).map Grid.toRows)
private def box27739_13_gram13_run0 : Option (Grid 12) := box27739_13_gram13_run0Rows.map Grid.ofRows
private theorem box27739_13_gram13_run0_eq : (box27739_13_gram11_right.bind (run row27739Orientation.signs 32 0xb186b1768176b6a586a56175a8b4b593b193765391536532867153418621b490954065bab6956175b384b0849174867365735273617321736153905391437632437182718071507140718270327097407310)) = box27739_13_gram13_run0 := by decide +kernel

private def box27739_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram13_run0.bind (run row27739Orientation.signs 9 0xb186b1768176b6a586a56175a8b4b593b193))).map Grid.toRows)
private def box27739_13_gram13_run32 : Option (Grid 12) := box27739_13_gram13_run32Rows.map Grid.ofRows
private theorem box27739_13_gram13_run32_eq : (box27739_13_gram13_run0.bind (run row27739Orientation.signs 9 0xb186b1768176b6a586a56175a8b4b593b193)) = box27739_13_gram13_run32 := by decide +kernel

private theorem box27739_13_gram13_run : box27739_13_gram11_right.bind (run row27739Orientation.signs 41 0xb186b1768176b6a586a56175a8b4b593b193765391536532867153418621b490954065bab6956175b384b0849174867365735273617321736153905391437632437182718071507140718270327097407310) = box27739_13_gram13_run32 :=
  run_from_eq row27739Orientation.signs 32 9 0xb186b1768176b6a586a56175a8b4b593b193765391536532867153418621b490954065bab6956175b384b0849174867365735273617321736153905391437632437182718071507140718270327097407310 box27739_13_gram13_run0_eq (box27739_13_gram13_run32_eq)

def box27739_13_gram13 : Tree 12 := .close 41 0xb186b1768176b6a586a56175a8b4b593b193765391536532867153418621b490954065bab6956175b384b0849174867365735273617321736153905391437632437182718071507140718270327097407310
private theorem box27739_13_gram13_checked : box27739_13_gram13.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27739_13_gram13_run (by decide +kernel)

def box27739_13_gram11 : Tree 12 := .split 23 0x954065bab695b5939053b781b7409540b193b0839153905365325341504140319540b38443718071507132707310 0 7 (122579062498220) box27739_13_gram12 box27739_13_gram13
private theorem box27739_13_gram11_checked : box27739_13_gram11.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box27739_13_gram11_run box27739_13_gram11_left_eq box27739_13_gram11_right_eq box27739_13_gram12_checked box27739_13_gram13_checked

def box27739_13_gram9 : Tree 12 := .split 12 0xb19395409130b38491539053534140314350954090535071 0 7 (118527277413538) box27739_13_gram10 box27739_13_gram11
private theorem box27739_13_gram9_checked : box27739_13_gram9.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27739_13_gram9_run box27739_13_gram9_left_eq box27739_13_gram9_right_eq box27739_13_gram10_checked box27739_13_gram11_checked

def box27739_13_gram5 : Tree 12 := .split 0 0x0 0 7 (110423707244174) box27739_13_gram6 box27739_13_gram9
private theorem box27739_13_gram5_checked : box27739_13_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27739_13_gram5_run box27739_13_gram5_left_eq box27739_13_gram5_right_eq box27739_13_gram6_checked box27739_13_gram9_checked

private def box27739_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_13_gram4_right.bind (run row27739Orientation.signs 25 0x5362325065ba63b9b6a5b695b59365936573527376325341325095407310b384527390535371437150714071703132707310))).map Grid.toRows)
private def box27739_13_gram14_run0 : Option (Grid 12) := box27739_13_gram14_run0Rows.map Grid.ofRows
private theorem box27739_13_gram14_run0_eq : (box27739_13_gram4_right.bind (run row27739Orientation.signs 25 0x5362325065ba63b9b6a5b695b59365936573527376325341325095407310b384527390535371437150714071703132707310)) = box27739_13_gram14_run0 := by decide +kernel

private theorem box27739_13_gram14_run : box27739_13_gram4_right.bind (run row27739Orientation.signs 25 0x5362325065ba63b9b6a5b695b59365936573527376325341325095407310b384527390535371437150714071703132707310) = box27739_13_gram14_run0 :=
  box27739_13_gram14_run0_eq

def box27739_13_gram14 : Tree 12 := .close 25 0x5362325065ba63b9b6a5b695b59365936573527376325341325095407310b384527390535371437150714071703132707310
private theorem box27739_13_gram14_checked : box27739_13_gram14.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27739_13_gram14_run (by decide +kernel)

def box27739_13_gram4 : Tree 12 := .split 6 0x705476534031435080715071 0 7 (126630847582903) box27739_13_gram5 box27739_13_gram14
private theorem box27739_13_gram4_checked : box27739_13_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_13_gram4_run box27739_13_gram4_left_eq box27739_13_gram4_right_eq box27739_13_gram5_checked box27739_13_gram14_checked

def box27739_13_gram0 : Tree 12 := .split 8 0x321021505021b1848571847143718541 0 7 (94216566905445) box27739_13_gram1 box27739_13_gram4
private theorem box27739_13_gram0_checked : box27739_13_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_13_start = true :=
  Tree.checkToFrom_split_eq box27739_13_gram0_run box27739_13_gram0_left_eq box27739_13_gram0_right_eq box27739_13_gram1_checked box27739_13_gram4_checked

def box27739_13 : CoherenceTree 12 := .box box27739_13_gram0

theorem box27739_13_checked : box27739_13.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27739_13_gram0)
    box27739_13_start_eq box27739_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
