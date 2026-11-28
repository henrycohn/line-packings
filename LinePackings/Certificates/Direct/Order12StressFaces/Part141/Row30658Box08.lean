module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30658_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30658Pattern row30658Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box30658_8_start : Option (Grid 12) := box30658_8_startRows.map Grid.ofRows
private theorem box30658_8_start_eq : (some (angleStart row30658Pattern row30658Cuts (209329421742506, 209698857649439))) = box30658_8_start := by decide +kernel

private def box30658_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_8_start.bind (run row30658Orientation.signs 32 0xa2878265b073a073708240827062a061806142b75287428773857185b475b265826560526487528791b69786b3865386827681a57685648563856185b175a175817576ba75ba53b853a898a682a6b9867586b486b38686b581b586a5a965))).map Grid.toRows)
private def box30658_8_gram0_run0 : Option (Grid 12) := box30658_8_gram0_run0Rows.map Grid.ofRows
private theorem box30658_8_gram0_run0_eq : (box30658_8_start.bind (run row30658Orientation.signs 32 0xa2878265b073a073708240827062a061806142b75287428773857185b475b265826560526487528791b69786b3865386827681a57685648563856185b175a175817576ba75ba53b853a898a682a6b9867586b486b38686b581b586a5a965)) = box30658_8_gram0_run0 := by decide +kernel

private def box30658_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_8_gram0_run0.bind (run row30658Orientation.signs 15 0xa2878265b073a073708240827062a061806142b75287428773857185b475))).map Grid.toRows)
private def box30658_8_gram0_run32 : Option (Grid 12) := box30658_8_gram0_run32Rows.map Grid.ofRows
private theorem box30658_8_gram0_run32_eq : (box30658_8_gram0_run0.bind (run row30658Orientation.signs 15 0xa2878265b073a073708240827062a061806142b75287428773857185b475)) = box30658_8_gram0_run32 := by decide +kernel

private theorem box30658_8_gram0_run : box30658_8_start.bind (run row30658Orientation.signs 47 0xa2878265b073a073708240827062a061806142b75287428773857185b475b265826560526487528791b69786b3865386827681a57685648563856185b175a175817576ba75ba53b853a898a682a6b9867586b486b38686b581b586a5a965) = box30658_8_gram0_run32 :=
  run_from_eq row30658Orientation.signs 32 15 0xa2878265b073a073708240827062a061806142b75287428773857185b475b265826560526487528791b69786b3865386827681a57685648563856185b175a175817576ba75ba53b853a898a682a6b9867586b486b38686b581b586a5a965 box30658_8_gram0_run0_eq (box30658_8_gram0_run32_eq)

private def box30658_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_8_gram0_run32 0 0 0 4 (101887622995515) false).map Grid.toRows)
private def box30658_8_gram0_left : Option (Grid 12) := box30658_8_gram0_leftRows.map Grid.ofRows
private theorem box30658_8_gram0_left_eq : splitChild? row30658Orientation.signs box30658_8_gram0_run32 0 0 0 4 (101887622995515) false = box30658_8_gram0_left := by decide +kernel

private def box30658_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_8_gram0_run32 0 0 0 4 (101887622995515) true).map Grid.toRows)
private def box30658_8_gram0_right : Option (Grid 12) := box30658_8_gram0_rightRows.map Grid.ofRows
private theorem box30658_8_gram0_right_eq : splitChild? row30658Orientation.signs box30658_8_gram0_run32 0 0 0 4 (101887622995515) true = box30658_8_gram0_right := by decide +kernel

private def box30658_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_8_gram0_left.bind (run row30658Orientation.signs 32 0x60a2b061a06160a2a06160a2a06160a2a06160a2a06160a2a061b07360a2a0827082b061a061b2a652a621a6a287826560a2a061528752a6826560a2a061a28752878265528752a6))).map Grid.toRows)
private def box30658_8_gram1_run0 : Option (Grid 12) := box30658_8_gram1_run0Rows.map Grid.ofRows
private theorem box30658_8_gram1_run0_eq : (box30658_8_gram0_left.bind (run row30658Orientation.signs 32 0x60a2b061a06160a2a06160a2a06160a2a06160a2a06160a2a061b07360a2a0827082b061a061b2a652a621a6a287826560a2a061528752a6826560a2a061a28752878265528752a6)) = box30658_8_gram1_run0 := by decide +kernel

private def box30658_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_8_gram1_run0.bind (run row30658Orientation.signs 4 0x60a2b061a06160a2))).map Grid.toRows)
private def box30658_8_gram1_run32 : Option (Grid 12) := box30658_8_gram1_run32Rows.map Grid.ofRows
private theorem box30658_8_gram1_run32_eq : (box30658_8_gram1_run0.bind (run row30658Orientation.signs 4 0x60a2b061a06160a2)) = box30658_8_gram1_run32 := by decide +kernel

private theorem box30658_8_gram1_run : box30658_8_gram0_left.bind (run row30658Orientation.signs 36 0x60a2b061a06160a2a06160a2a06160a2a06160a2a06160a2a061b07360a2a0827082b061a061b2a652a621a6a287826560a2a061528752a6826560a2a061a28752878265528752a6) = box30658_8_gram1_run32 :=
  run_from_eq row30658Orientation.signs 32 4 0x60a2b061a06160a2a06160a2a06160a2a06160a2a06160a2a061b07360a2a0827082b061a061b2a652a621a6a287826560a2a061528752a6826560a2a061a28752878265528752a6 box30658_8_gram1_run0_eq (box30658_8_gram1_run32_eq)

private def box30658_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_8_gram1_run32 0 0 0 11 (-26749244517928) false).map Grid.toRows)
private def box30658_8_gram1_left : Option (Grid 12) := box30658_8_gram1_leftRows.map Grid.ofRows
private theorem box30658_8_gram1_left_eq : splitChild? row30658Orientation.signs box30658_8_gram1_run32 0 0 0 11 (-26749244517928) false = box30658_8_gram1_left := by decide +kernel

private def box30658_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_8_gram1_run32 0 0 0 11 (-26749244517928) true).map Grid.toRows)
private def box30658_8_gram1_right : Option (Grid 12) := box30658_8_gram1_rightRows.map Grid.ofRows
private theorem box30658_8_gram1_right_eq : splitChild? row30658Orientation.signs box30658_8_gram1_run32 0 0 0 11 (-26749244517928) true = box30658_8_gram1_right := by decide +kernel

private def box30658_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_8_gram1_left.bind (run row30658Orientation.signs 32 0x719691869785618581757194917497549853975373b2538271625481813021303120321032b721b791b6b9a6a986958673856185b17581753175719498539753312032b791b6b9a621a6a9869586b38653867385a1856185b1758175719498539753637291b6b9a6a986958653867385985353826372807232a032b7a0b270b2b370))).map Grid.toRows)
private def box30658_8_gram2_run0 : Option (Grid 12) := box30658_8_gram2_run0Rows.map Grid.ofRows
private theorem box30658_8_gram2_run0_eq : (box30658_8_gram1_left.bind (run row30658Orientation.signs 32 0x719691869785618581757194917497549853975373b2538271625481813021303120321032b721b791b6b9a6a986958673856185b17581753175719498539753312032b791b6b9a621a6a9869586b38653867385a1856185b1758175719498539753637291b6b9a6a986958653867385985353826372807232a032b7a0b270b2b370)) = box30658_8_gram2_run0 := by decide +kernel

private def box30658_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_8_gram2_run0.bind (run row30658Orientation.signs 32 0x719691869785618581757194917497549853975373b2538271625481813021303120321032b721b791b6b9a6a986958673856185b175817531757194985397533120))).map Grid.toRows)
private def box30658_8_gram2_run32 : Option (Grid 12) := box30658_8_gram2_run32Rows.map Grid.ofRows
private theorem box30658_8_gram2_run32_eq : (box30658_8_gram2_run0.bind (run row30658Orientation.signs 32 0x719691869785618581757194917497549853975373b2538271625481813021303120321032b721b791b6b9a6a986958673856185b175817531757194985397533120)) = box30658_8_gram2_run32 := by decide +kernel

private def box30658_8_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_8_gram2_run32.bind (run row30658Orientation.signs 1 0x7196))).map Grid.toRows)
private def box30658_8_gram2_run64 : Option (Grid 12) := box30658_8_gram2_run64Rows.map Grid.ofRows
private theorem box30658_8_gram2_run64_eq : (box30658_8_gram2_run32.bind (run row30658Orientation.signs 1 0x7196)) = box30658_8_gram2_run64 := by decide +kernel

private theorem box30658_8_gram2_run : box30658_8_gram1_left.bind (run row30658Orientation.signs 65 0x719691869785618581757194917497549853975373b2538271625481813021303120321032b721b791b6b9a6a986958673856185b17581753175719498539753312032b791b6b9a621a6a9869586b38653867385a1856185b1758175719498539753637291b6b9a6a986958653867385985353826372807232a032b7a0b270b2b370) = box30658_8_gram2_run64 :=
  run_from_eq row30658Orientation.signs 32 33 0x719691869785618581757194917497549853975373b2538271625481813021303120321032b721b791b6b9a6a986958673856185b17581753175719498539753312032b791b6b9a621a6a9869586b38653867385a1856185b1758175719498539753637291b6b9a6a986958653867385985353826372807232a032b7a0b270b2b370 box30658_8_gram2_run0_eq (run_from_eq row30658Orientation.signs 32 1 0x719691869785618581757194917497549853975373b2538271625481813021303120321032b721b791b6b9a6a986958673856185b175817531757194985397533120 box30658_8_gram2_run32_eq (box30658_8_gram2_run64_eq))

def box30658_8_gram2 : Tree 12 := .close 65 0x719691869785618581757194917497549853975373b2538271625481813021303120321032b721b791b6b9a6a986958673856185b17581753175719498539753312032b791b6b9a621a6a9869586b38653867385a1856185b1758175719498539753637291b6b9a6a986958653867385985353826372807232a032b7a0b270b2b370
private theorem box30658_8_gram2_checked : box30658_8_gram2.checkToFrom row30658Orientation.signs (fun _ => false) box30658_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box30658_8_gram2_run (by decide +kernel)

private def box30658_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_8_gram1_right.bind (run row30658Orientation.signs 32 0x70967086975480939083608360a270625481a061806163a9a97698769076a185618584758175975460a2607271625481a061a1856185817570b260a271626152a06121b0))).map Grid.toRows)
private def box30658_8_gram3_run0 : Option (Grid 12) := box30658_8_gram3_run0Rows.map Grid.ofRows
private theorem box30658_8_gram3_run0_eq : (box30658_8_gram1_right.bind (run row30658Orientation.signs 32 0x70967086975480939083608360a270625481a061806163a9a97698769076a185618584758175975460a2607271625481a061a1856185817570b260a271626152a06121b0)) = box30658_8_gram3_run0 := by decide +kernel

private def box30658_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_8_gram3_run0.bind (run row30658Orientation.signs 2 0x70967086))).map Grid.toRows)
private def box30658_8_gram3_run32 : Option (Grid 12) := box30658_8_gram3_run32Rows.map Grid.ofRows
private theorem box30658_8_gram3_run32_eq : (box30658_8_gram3_run0.bind (run row30658Orientation.signs 2 0x70967086)) = box30658_8_gram3_run32 := by decide +kernel

private theorem box30658_8_gram3_run : box30658_8_gram1_right.bind (run row30658Orientation.signs 34 0x70967086975480939083608360a270625481a061806163a9a97698769076a185618584758175975460a2607271625481a061a1856185817570b260a271626152a06121b0) = box30658_8_gram3_run32 :=
  run_from_eq row30658Orientation.signs 32 2 0x70967086975480939083608360a270625481a061806163a9a97698769076a185618584758175975460a2607271625481a061a1856185817570b260a271626152a06121b0 box30658_8_gram3_run0_eq (box30658_8_gram3_run32_eq)

def box30658_8_gram3 : Tree 12 := .close 34 0x70967086975480939083608360a270625481a061806163a9a97698769076a185618584758175975460a2607271625481a061a1856185817570b260a271626152a06121b0
private theorem box30658_8_gram3_checked : box30658_8_gram3.checkToFrom row30658Orientation.signs (fun _ => false) box30658_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box30658_8_gram3_run (by decide +kernel)

def box30658_8_gram1 : Tree 12 := .split 36 0x60a2b061a06160a2a06160a2a06160a2a06160a2a06160a2a061b07360a2a0827082b061a061b2a652a621a6a287826560a2a061528752a6826560a2a061a28752878265528752a6 0 11 (-26749244517928) box30658_8_gram2 box30658_8_gram3
private theorem box30658_8_gram1_checked : box30658_8_gram1.checkToFrom row30658Orientation.signs (fun _ => false) box30658_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30658_8_gram1_run box30658_8_gram1_left_eq box30658_8_gram1_right_eq box30658_8_gram2_checked box30658_8_gram3_checked

private def box30658_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_8_gram0_right.bind (run row30658Orientation.signs 6 0x607232a0b2a6a0b2b0419041))).map Grid.toRows)
private def box30658_8_gram4_run0 : Option (Grid 12) := box30658_8_gram4_run0Rows.map Grid.ofRows
private theorem box30658_8_gram4_run0_eq : (box30658_8_gram0_right.bind (run row30658Orientation.signs 6 0x607232a0b2a6a0b2b0419041)) = box30658_8_gram4_run0 := by decide +kernel

private theorem box30658_8_gram4_run : box30658_8_gram0_right.bind (run row30658Orientation.signs 6 0x607232a0b2a6a0b2b0419041) = box30658_8_gram4_run0 :=
  box30658_8_gram4_run0_eq

private def box30658_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_8_gram4_run0 0 0 4 6 (-113732448730442) false).map Grid.toRows)
private def box30658_8_gram4_left : Option (Grid 12) := box30658_8_gram4_leftRows.map Grid.ofRows
private theorem box30658_8_gram4_left_eq : splitChild? row30658Orientation.signs box30658_8_gram4_run0 0 0 4 6 (-113732448730442) false = box30658_8_gram4_left := by decide +kernel

private def box30658_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_8_gram4_run0 0 0 4 6 (-113732448730442) true).map Grid.toRows)
private def box30658_8_gram4_right : Option (Grid 12) := box30658_8_gram4_rightRows.map Grid.ofRows
private theorem box30658_8_gram4_right_eq : splitChild? row30658Orientation.signs box30658_8_gram4_run0 0 0 4 6 (-113732448730442) true = box30658_8_gram4_right := by decide +kernel

private def box30658_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_8_gram4_left.bind (run row30658Orientation.signs 8 0x70b8b0a6a093809370b2a97698769764))).map Grid.toRows)
private def box30658_8_gram5_run0 : Option (Grid 12) := box30658_8_gram5_run0Rows.map Grid.ofRows
private theorem box30658_8_gram5_run0_eq : (box30658_8_gram4_left.bind (run row30658Orientation.signs 8 0x70b8b0a6a093809370b2a97698769764)) = box30658_8_gram5_run0 := by decide +kernel

private theorem box30658_8_gram5_run : box30658_8_gram4_left.bind (run row30658Orientation.signs 8 0x70b8b0a6a093809370b2a97698769764) = box30658_8_gram5_run0 :=
  box30658_8_gram5_run0_eq

def box30658_8_gram5 : Tree 12 := .close 8 0x70b8b0a6a093809370b2a97698769764
private theorem box30658_8_gram5_checked : box30658_8_gram5.checkToFrom row30658Orientation.signs (fun _ => false) box30658_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box30658_8_gram5_run (by decide +kernel)

private def box30658_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_8_gram4_right.bind (run row30658Orientation.signs 19 0x90539043405190415041431043a791b6a4865486538684766185b17581753175716463a25062))).map Grid.toRows)
private def box30658_8_gram6_run0 : Option (Grid 12) := box30658_8_gram6_run0Rows.map Grid.ofRows
private theorem box30658_8_gram6_run0_eq : (box30658_8_gram4_right.bind (run row30658Orientation.signs 19 0x90539043405190415041431043a791b6a4865486538684766185b17581753175716463a25062)) = box30658_8_gram6_run0 := by decide +kernel

private theorem box30658_8_gram6_run : box30658_8_gram4_right.bind (run row30658Orientation.signs 19 0x90539043405190415041431043a791b6a4865486538684766185b17581753175716463a25062) = box30658_8_gram6_run0 :=
  box30658_8_gram6_run0_eq

def box30658_8_gram6 : Tree 12 := .close 19 0x90539043405190415041431043a791b6a4865486538684766185b17581753175716463a25062
private theorem box30658_8_gram6_checked : box30658_8_gram6.checkToFrom row30658Orientation.signs (fun _ => false) box30658_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box30658_8_gram6_run (by decide +kernel)

def box30658_8_gram4 : Tree 12 := .split 6 0x607232a0b2a6a0b2b0419041 4 6 (-113732448730442) box30658_8_gram5 box30658_8_gram6
private theorem box30658_8_gram4_checked : box30658_8_gram4.checkToFrom row30658Orientation.signs (fun _ => false) box30658_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30658_8_gram4_run box30658_8_gram4_left_eq box30658_8_gram4_right_eq box30658_8_gram5_checked box30658_8_gram6_checked

def box30658_8_gram0 : Tree 12 := .split 47 0xa2878265b073a073708240827062a061806142b75287428773857185b475b265826560526487528791b69786b3865386827681a57685648563856185b175a175817576ba75ba53b853a898a682a6b9867586b486b38686b581b586a5a965 0 4 (101887622995515) box30658_8_gram1 box30658_8_gram4
private theorem box30658_8_gram0_checked : box30658_8_gram0.checkToFrom row30658Orientation.signs (fun _ => false) box30658_8_start = true :=
  Tree.checkToFrom_split_eq box30658_8_gram0_run box30658_8_gram0_left_eq box30658_8_gram0_right_eq box30658_8_gram1_checked box30658_8_gram4_checked

def box30658_8 : CoherenceTree 12 := .box box30658_8_gram0

theorem box30658_8_checked : box30658_8.withAngles row30658Pattern row30658Orientation.signs row30658Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30658Pattern) (s := row30658Orientation.signs) (cuts := row30658Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30658_8_gram0)
    box30658_8_start_eq box30658_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
