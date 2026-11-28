module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box00.Bounds

/-! # Gram checks for row 21932 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21932_0_gram16_run : box21932_0_gram0_right.bind (run row21932Orientation.signs 0 0x0) = box21932_0_gram0_right :=
  run_from_zero row21932Orientation.signs 0 box21932_0_gram0_right

private def box21932_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram0_right 0 0 2 4 (-58975495404958) false).map Grid.toRows)
private def box21932_0_gram16_left : Option (Grid 12) := box21932_0_gram16_leftRows.map Grid.ofRows
private theorem box21932_0_gram16_left_eq : splitChild? row21932Orientation.signs box21932_0_gram0_right 0 0 2 4 (-58975495404958) false = box21932_0_gram16_left := by decide +kernel

private def box21932_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram0_right 0 0 2 4 (-58975495404958) true).map Grid.toRows)
private def box21932_0_gram16_right : Option (Grid 12) := box21932_0_gram16_rightRows.map Grid.ofRows
private theorem box21932_0_gram16_right_eq : splitChild? row21932Orientation.signs box21932_0_gram0_right 0 0 2 4 (-58975495404958) true = box21932_0_gram16_right := by decide +kernel

private def box21932_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram16_left.bind (run row21932Orientation.signs 2 0x70647642))).map Grid.toRows)
private def box21932_0_gram17_run0 : Option (Grid 12) := box21932_0_gram17_run0Rows.map Grid.ofRows
private theorem box21932_0_gram17_run0_eq : (box21932_0_gram16_left.bind (run row21932Orientation.signs 2 0x70647642)) = box21932_0_gram17_run0 := by decide +kernel

private theorem box21932_0_gram17_run : box21932_0_gram16_left.bind (run row21932Orientation.signs 2 0x70647642) = box21932_0_gram17_run0 :=
  box21932_0_gram17_run0_eq

private def box21932_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram17_run0 0 0 1 2 (76634095005883) false).map Grid.toRows)
private def box21932_0_gram17_left : Option (Grid 12) := box21932_0_gram17_leftRows.map Grid.ofRows
private theorem box21932_0_gram17_left_eq : splitChild? row21932Orientation.signs box21932_0_gram17_run0 0 0 1 2 (76634095005883) false = box21932_0_gram17_left := by decide +kernel

private def box21932_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram17_run0 0 0 1 2 (76634095005883) true).map Grid.toRows)
private def box21932_0_gram17_right : Option (Grid 12) := box21932_0_gram17_rightRows.map Grid.ofRows
private theorem box21932_0_gram17_right_eq : splitChild? row21932Orientation.signs box21932_0_gram17_run0 0 0 1 2 (76634095005883) true = box21932_0_gram17_right := by decide +kernel

private def box21932_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram17_left.bind (run row21932Orientation.signs 8 0x32102153532132102153532150213210))).map Grid.toRows)
private def box21932_0_gram18_run0 : Option (Grid 12) := box21932_0_gram18_run0Rows.map Grid.ofRows
private theorem box21932_0_gram18_run0_eq : (box21932_0_gram17_left.bind (run row21932Orientation.signs 8 0x32102153532132102153532150213210)) = box21932_0_gram18_run0 := by decide +kernel

private theorem box21932_0_gram18_run : box21932_0_gram17_left.bind (run row21932Orientation.signs 8 0x32102153532132102153532150213210) = box21932_0_gram18_run0 :=
  box21932_0_gram18_run0_eq

private def box21932_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram18_run0 0 0 2 4 (-81658304070482) false).map Grid.toRows)
private def box21932_0_gram18_left : Option (Grid 12) := box21932_0_gram18_leftRows.map Grid.ofRows
private theorem box21932_0_gram18_left_eq : splitChild? row21932Orientation.signs box21932_0_gram18_run0 0 0 2 4 (-81658304070482) false = box21932_0_gram18_left := by decide +kernel

private def box21932_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram18_run0 0 0 2 4 (-81658304070482) true).map Grid.toRows)
private def box21932_0_gram18_right : Option (Grid 12) := box21932_0_gram18_rightRows.map Grid.ofRows
private theorem box21932_0_gram18_right_eq : splitChild? row21932Orientation.signs box21932_0_gram18_run0 0 0 2 4 (-81658304070482) true = box21932_0_gram18_right := by decide +kernel

private def box21932_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram18_left.bind (run row21932Orientation.signs 18 0x813282719460716461728132827140517164617254327164614261726072764270424321))).map Grid.toRows)
private def box21932_0_gram19_run0 : Option (Grid 12) := box21932_0_gram19_run0Rows.map Grid.ofRows
private theorem box21932_0_gram19_run0_eq : (box21932_0_gram18_left.bind (run row21932Orientation.signs 18 0x813282719460716461728132827140517164617254327164614261726072764270424321)) = box21932_0_gram19_run0 := by decide +kernel

private theorem box21932_0_gram19_run : box21932_0_gram18_left.bind (run row21932Orientation.signs 18 0x813282719460716461728132827140517164617254327164614261726072764270424321) = box21932_0_gram19_run0 :=
  box21932_0_gram19_run0_eq

private def box21932_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram19_run0 0 0 1 2 (60820908172956) false).map Grid.toRows)
private def box21932_0_gram19_left : Option (Grid 12) := box21932_0_gram19_leftRows.map Grid.ofRows
private theorem box21932_0_gram19_left_eq : splitChild? row21932Orientation.signs box21932_0_gram19_run0 0 0 1 2 (60820908172956) false = box21932_0_gram19_left := by decide +kernel

private def box21932_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram19_run0 0 0 1 2 (60820908172956) true).map Grid.toRows)
private def box21932_0_gram19_right : Option (Grid 12) := box21932_0_gram19_rightRows.map Grid.ofRows
private theorem box21932_0_gram19_right_eq : splitChild? row21932Orientation.signs box21932_0_gram19_run0 0 0 1 2 (60820908172956) true = box21932_0_gram19_right := by decide +kernel

private def box21932_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram19_left.bind (run row21932Orientation.signs 32 0x40a9a086a9b5a58486748693985395439043637260728532843280328271435154315421732153214321702194602150634095103210a5868674716421539143904361726072614285328132827143513251405165415431842154215321432170215021))).map Grid.toRows)
private def box21932_0_gram20_run0 : Option (Grid 12) := box21932_0_gram20_run0Rows.map Grid.ofRows
private theorem box21932_0_gram20_run0_eq : (box21932_0_gram19_left.bind (run row21932Orientation.signs 32 0x40a9a086a9b5a58486748693985395439043637260728532843280328271435154315421732153214321702194602150634095103210a5868674716421539143904361726072614285328132827143513251405165415431842154215321432170215021)) = box21932_0_gram20_run0 := by decide +kernel

private def box21932_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram20_run0.bind (run row21932Orientation.signs 18 0x40a9a086a9b5a58486748693985395439043637260728532843280328271435154315421))).map Grid.toRows)
private def box21932_0_gram20_run32 : Option (Grid 12) := box21932_0_gram20_run32Rows.map Grid.ofRows
private theorem box21932_0_gram20_run32_eq : (box21932_0_gram20_run0.bind (run row21932Orientation.signs 18 0x40a9a086a9b5a58486748693985395439043637260728532843280328271435154315421)) = box21932_0_gram20_run32 := by decide +kernel

private theorem box21932_0_gram20_run : box21932_0_gram19_left.bind (run row21932Orientation.signs 50 0x40a9a086a9b5a58486748693985395439043637260728532843280328271435154315421732153214321702194602150634095103210a5868674716421539143904361726072614285328132827143513251405165415431842154215321432170215021) = box21932_0_gram20_run32 :=
  run_from_eq row21932Orientation.signs 32 18 0x40a9a086a9b5a58486748693985395439043637260728532843280328271435154315421732153214321702194602150634095103210a5868674716421539143904361726072614285328132827143513251405165415431842154215321432170215021 box21932_0_gram20_run0_eq (box21932_0_gram20_run32_eq)

def box21932_0_gram20 : Tree 12 := .close 50 0x40a9a086a9b5a58486748693985395439043637260728532843280328271435154315421732153214321702194602150634095103210a5868674716421539143904361726072614285328132827143513251405165415431842154215321432170215021
private theorem box21932_0_gram20_checked : box21932_0_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box21932_0_gram20_run (by decide +kernel)

private def box21932_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram19_right.bind (run row21932Orientation.signs 28 0x7164908381328032987182717321914361726072976281328271702194607164924390436172614281328271405154215321432150213210))).map Grid.toRows)
private def box21932_0_gram21_run0 : Option (Grid 12) := box21932_0_gram21_run0Rows.map Grid.ofRows
private theorem box21932_0_gram21_run0_eq : (box21932_0_gram19_right.bind (run row21932Orientation.signs 28 0x7164908381328032987182717321914361726072976281328271702194607164924390436172614281328271405154215321432150213210)) = box21932_0_gram21_run0 := by decide +kernel

private theorem box21932_0_gram21_run : box21932_0_gram19_right.bind (run row21932Orientation.signs 28 0x7164908381328032987182717321914361726072976281328271702194607164924390436172614281328271405154215321432150213210) = box21932_0_gram21_run0 :=
  box21932_0_gram21_run0_eq

private def box21932_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram21_run0 0 0 2 4 (-92999708403244) false).map Grid.toRows)
private def box21932_0_gram21_left : Option (Grid 12) := box21932_0_gram21_leftRows.map Grid.ofRows
private theorem box21932_0_gram21_left_eq : splitChild? row21932Orientation.signs box21932_0_gram21_run0 0 0 2 4 (-92999708403244) false = box21932_0_gram21_left := by decide +kernel

private def box21932_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram21_run0 0 0 2 4 (-92999708403244) true).map Grid.toRows)
private def box21932_0_gram21_right : Option (Grid 12) := box21932_0_gram21_rightRows.map Grid.ofRows
private theorem box21932_0_gram21_right_eq : splitChild? row21932Orientation.signs box21932_0_gram21_run0 0 0 2 4 (-92999708403244) true = box21932_0_gram21_right := by decide +kernel

private def box21932_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram21_left.bind (run row21932Orientation.signs 32 0xa5415490946095baa5b9a586a186a9b5a67486939083a7539543a3826572637261726072a342853275328132803286719571827173219460a940a586a086a674a27471647064a15486939083a743a243867263726172607297627642654273426142704285328132803298718271542143218021402194609240))).map Grid.toRows)
private def box21932_0_gram22_run0 : Option (Grid 12) := box21932_0_gram22_run0Rows.map Grid.ofRows
private theorem box21932_0_gram22_run0_eq : (box21932_0_gram21_left.bind (run row21932Orientation.signs 32 0xa5415490946095baa5b9a586a186a9b5a67486939083a7539543a3826572637261726072a342853275328132803286719571827173219460a940a586a086a674a27471647064a15486939083a743a243867263726172607297627642654273426142704285328132803298718271542143218021402194609240)) = box21932_0_gram22_run0 := by decide +kernel

private def box21932_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram22_run0.bind (run row21932Orientation.signs 29 0xa5415490946095baa5b9a586a186a9b5a67486939083a7539543a3826572637261726072a342853275328132803286719571827173219460a940))).map Grid.toRows)
private def box21932_0_gram22_run32 : Option (Grid 12) := box21932_0_gram22_run32Rows.map Grid.ofRows
private theorem box21932_0_gram22_run32_eq : (box21932_0_gram22_run0.bind (run row21932Orientation.signs 29 0xa5415490946095baa5b9a586a186a9b5a67486939083a7539543a3826572637261726072a342853275328132803286719571827173219460a940)) = box21932_0_gram22_run32 := by decide +kernel

private theorem box21932_0_gram22_run : box21932_0_gram21_left.bind (run row21932Orientation.signs 61 0xa5415490946095baa5b9a586a186a9b5a67486939083a7539543a3826572637261726072a342853275328132803286719571827173219460a940a586a086a674a27471647064a15486939083a743a243867263726172607297627642654273426142704285328132803298718271542143218021402194609240) = box21932_0_gram22_run32 :=
  run_from_eq row21932Orientation.signs 32 29 0xa5415490946095baa5b9a586a186a9b5a67486939083a7539543a3826572637261726072a342853275328132803286719571827173219460a940a586a086a674a27471647064a15486939083a743a243867263726172607297627642654273426142704285328132803298718271542143218021402194609240 box21932_0_gram22_run0_eq (box21932_0_gram22_run32_eq)

def box21932_0_gram22 : Tree 12 := .close 61 0xa5415490946095baa5b9a586a186a9b5a67486939083a7539543a3826572637261726072a342853275328132803286719571827173219460a940a586a086a674a27471647064a15486939083a743a243867263726172607297627642654273426142704285328132803298718271542143218021402194609240
private theorem box21932_0_gram22_checked : box21932_0_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box21932_0_gram22_run (by decide +kernel)

private def box21932_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram21_right.bind (run row21932Orientation.signs 32 0x95baa5b9a586a9b5a58486749543853284328671827165419460a9409510a586a08686747164904360727642654261427042853284328132827140515421432180219460))).map Grid.toRows)
private def box21932_0_gram23_run0 : Option (Grid 12) := box21932_0_gram23_run0Rows.map Grid.ofRows
private theorem box21932_0_gram23_run0_eq : (box21932_0_gram21_right.bind (run row21932Orientation.signs 32 0x95baa5b9a586a9b5a58486749543853284328671827165419460a9409510a586a08686747164904360727642654261427042853284328132827140515421432180219460)) = box21932_0_gram23_run0 := by decide +kernel

private def box21932_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram23_run0.bind (run row21932Orientation.signs 2 0x95baa5b9))).map Grid.toRows)
private def box21932_0_gram23_run32 : Option (Grid 12) := box21932_0_gram23_run32Rows.map Grid.ofRows
private theorem box21932_0_gram23_run32_eq : (box21932_0_gram23_run0.bind (run row21932Orientation.signs 2 0x95baa5b9)) = box21932_0_gram23_run32 := by decide +kernel

private theorem box21932_0_gram23_run : box21932_0_gram21_right.bind (run row21932Orientation.signs 34 0x95baa5b9a586a9b5a58486749543853284328671827165419460a9409510a586a08686747164904360727642654261427042853284328132827140515421432180219460) = box21932_0_gram23_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0x95baa5b9a586a9b5a58486749543853284328671827165419460a9409510a586a08686747164904360727642654261427042853284328132827140515421432180219460 box21932_0_gram23_run0_eq (box21932_0_gram23_run32_eq)

def box21932_0_gram23 : Tree 12 := .close 34 0x95baa5b9a586a9b5a58486749543853284328671827165419460a9409510a586a08686747164904360727642654261427042853284328132827140515421432180219460
private theorem box21932_0_gram23_checked : box21932_0_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box21932_0_gram23_run (by decide +kernel)

def box21932_0_gram21 : Tree 12 := .split 28 0x7164908381328032987182717321914361726072976281328271702194607164924390436172614281328271405154215321432150213210 2 4 (-92999708403244) box21932_0_gram22 box21932_0_gram23
private theorem box21932_0_gram21_checked : box21932_0_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_0_gram21_run box21932_0_gram21_left_eq box21932_0_gram21_right_eq box21932_0_gram22_checked box21932_0_gram23_checked

def box21932_0_gram19 : Tree 12 := .split 18 0x813282719460716461728132827140517164617254327164614261726072764270424321 1 2 (60820908172956) box21932_0_gram20 box21932_0_gram21
private theorem box21932_0_gram19_checked : box21932_0_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box21932_0_gram19_run box21932_0_gram19_left_eq box21932_0_gram19_right_eq box21932_0_gram20_checked box21932_0_gram21_checked

private def box21932_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram18_right.bind (run row21932Orientation.signs 10 0x9460405190436172764254324051543154214321))).map Grid.toRows)
private def box21932_0_gram24_run0 : Option (Grid 12) := box21932_0_gram24_run0Rows.map Grid.ofRows
private theorem box21932_0_gram24_run0_eq : (box21932_0_gram18_right.bind (run row21932Orientation.signs 10 0x9460405190436172764254324051543154214321)) = box21932_0_gram24_run0 := by decide +kernel

private theorem box21932_0_gram24_run : box21932_0_gram18_right.bind (run row21932Orientation.signs 10 0x9460405190436172764254324051543154214321) = box21932_0_gram24_run0 :=
  box21932_0_gram24_run0_eq

private def box21932_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram24_run0 0 0 1 2 (60820908172956) false).map Grid.toRows)
private def box21932_0_gram24_left : Option (Grid 12) := box21932_0_gram24_leftRows.map Grid.ofRows
private theorem box21932_0_gram24_left_eq : splitChild? row21932Orientation.signs box21932_0_gram24_run0 0 0 1 2 (60820908172956) false = box21932_0_gram24_left := by decide +kernel

private def box21932_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram24_run0 0 0 1 2 (60820908172956) true).map Grid.toRows)
private def box21932_0_gram24_right : Option (Grid 12) := box21932_0_gram24_rightRows.map Grid.ofRows
private theorem box21932_0_gram24_right_eq : splitChild? row21932Orientation.signs box21932_0_gram24_run0 0 0 1 2 (60820908172956) true = box21932_0_gram24_right := by decide +kernel

private def box21932_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram24_left.bind (run row21932Orientation.signs 32 0x40a9a096a086a9b5a065a584849398539543a0439043607285328432803282714351654154315421532143217021946021503210a586867471642153904361428532843281328271435132514051654154315421532143215021))).map Grid.toRows)
private def box21932_0_gram25_run0 : Option (Grid 12) := box21932_0_gram25_run0Rows.map Grid.ofRows
private theorem box21932_0_gram25_run0_eq : (box21932_0_gram24_left.bind (run row21932Orientation.signs 32 0x40a9a096a086a9b5a065a584849398539543a0439043607285328432803282714351654154315421532143217021946021503210a586867471642153904361428532843281328271435132514051654154315421532143215021)) = box21932_0_gram25_run0 := by decide +kernel

private def box21932_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram25_run0.bind (run row21932Orientation.signs 13 0x40a9a096a086a9b5a065a584849398539543a043904360728532))).map Grid.toRows)
private def box21932_0_gram25_run32 : Option (Grid 12) := box21932_0_gram25_run32Rows.map Grid.ofRows
private theorem box21932_0_gram25_run32_eq : (box21932_0_gram25_run0.bind (run row21932Orientation.signs 13 0x40a9a096a086a9b5a065a584849398539543a043904360728532)) = box21932_0_gram25_run32 := by decide +kernel

private theorem box21932_0_gram25_run : box21932_0_gram24_left.bind (run row21932Orientation.signs 45 0x40a9a096a086a9b5a065a584849398539543a0439043607285328432803282714351654154315421532143217021946021503210a586867471642153904361428532843281328271435132514051654154315421532143215021) = box21932_0_gram25_run32 :=
  run_from_eq row21932Orientation.signs 32 13 0x40a9a096a086a9b5a065a584849398539543a0439043607285328432803282714351654154315421532143217021946021503210a586867471642153904361428532843281328271435132514051654154315421532143215021 box21932_0_gram25_run0_eq (box21932_0_gram25_run32_eq)

def box21932_0_gram25 : Tree 12 := .close 45 0x40a9a096a086a9b5a065a584849398539543a0439043607285328432803282714351654154315421532143217021946021503210a586867471642153904361428532843281328271435132514051654154315421532143215021
private theorem box21932_0_gram25_checked : box21932_0_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box21932_0_gram25_run (by decide +kernel)

private def box21932_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram24_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b595baa5b9a9b595baa5b9a586a086a9b58674a940843095baa5b9a586a086a9b5853284328132803282718021a94095baa586a086a9b58674853284328132803282718021a940843095baa586a086a9b58674853284328132803282718021a9408430a586a0868674853284328132827180218430813282718021813282719543813282719460951091439043813282714051654194607164904361425432405154215321432150213210))).map Grid.toRows)
private def box21932_0_gram26_run0 : Option (Grid 12) := box21932_0_gram26_run0Rows.map Grid.ofRows
private theorem box21932_0_gram26_run0_eq : (box21932_0_gram24_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b595baa5b9a9b595baa5b9a586a086a9b58674a940843095baa5b9a586a086a9b5853284328132803282718021a94095baa586a086a9b58674853284328132803282718021a940843095baa586a086a9b58674853284328132803282718021a9408430a586a0868674853284328132827180218430813282718021813282719543813282719460951091439043813282714051654194607164904361425432405154215321432150213210)) = box21932_0_gram26_run0 := by decide +kernel

private def box21932_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram26_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a9b595baa5b9a9b595baa5b9a586a086a9b58674a940843095baa5b9a586a086a9b5853284328132803282718021a94095baa586a086a9b58674853284328132803282718021a940843095baa586a086a9b58674853284328132803282718021a9408430a586a08686748532))).map Grid.toRows)
private def box21932_0_gram26_run32 : Option (Grid 12) := box21932_0_gram26_run32Rows.map Grid.ofRows
private theorem box21932_0_gram26_run32_eq : (box21932_0_gram26_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a9b595baa5b9a9b595baa5b9a586a086a9b58674a940843095baa5b9a586a086a9b5853284328132803282718021a94095baa586a086a9b58674853284328132803282718021a940843095baa586a086a9b58674853284328132803282718021a9408430a586a08686748532)) = box21932_0_gram26_run32 := by decide +kernel

private def box21932_0_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram26_run32.bind (run row21932Orientation.signs 24 0x95baa5b9a9b595baa5b9a9b595baa5b9a586a086a9b58674a940843095baa5b9a586a086a9b585328432813280328271))).map Grid.toRows)
private def box21932_0_gram26_run64 : Option (Grid 12) := box21932_0_gram26_run64Rows.map Grid.ofRows
private theorem box21932_0_gram26_run64_eq : (box21932_0_gram26_run32.bind (run row21932Orientation.signs 24 0x95baa5b9a9b595baa5b9a9b595baa5b9a586a086a9b58674a940843095baa5b9a586a086a9b585328432813280328271)) = box21932_0_gram26_run64 := by decide +kernel

private theorem box21932_0_gram26_run : box21932_0_gram24_right.bind (run row21932Orientation.signs 88 0x95baa5b9a9b595baa5b9a9b595baa5b9a586a086a9b58674a940843095baa5b9a586a086a9b5853284328132803282718021a94095baa586a086a9b58674853284328132803282718021a940843095baa586a086a9b58674853284328132803282718021a9408430a586a0868674853284328132827180218430813282718021813282719543813282719460951091439043813282714051654194607164904361425432405154215321432150213210) = box21932_0_gram26_run64 :=
  run_from_eq row21932Orientation.signs 32 56 0x95baa5b9a9b595baa5b9a9b595baa5b9a586a086a9b58674a940843095baa5b9a586a086a9b5853284328132803282718021a94095baa586a086a9b58674853284328132803282718021a940843095baa586a086a9b58674853284328132803282718021a9408430a586a0868674853284328132827180218430813282718021813282719543813282719460951091439043813282714051654194607164904361425432405154215321432150213210 box21932_0_gram26_run0_eq (run_from_eq row21932Orientation.signs 32 24 0x95baa5b9a9b595baa5b9a9b595baa5b9a586a086a9b58674a940843095baa5b9a586a086a9b5853284328132803282718021a94095baa586a086a9b58674853284328132803282718021a940843095baa586a086a9b58674853284328132803282718021a9408430a586a08686748532 box21932_0_gram26_run32_eq (box21932_0_gram26_run64_eq))

private def box21932_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram26_run64 0 0 2 4 (-70316899737720) false).map Grid.toRows)
private def box21932_0_gram26_left : Option (Grid 12) := box21932_0_gram26_leftRows.map Grid.ofRows
private theorem box21932_0_gram26_left_eq : splitChild? row21932Orientation.signs box21932_0_gram26_run64 0 0 2 4 (-70316899737720) false = box21932_0_gram26_left := by decide +kernel

private def box21932_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram26_run64 0 0 2 4 (-70316899737720) true).map Grid.toRows)
private def box21932_0_gram26_right : Option (Grid 12) := box21932_0_gram26_rightRows.map Grid.ofRows
private theorem box21932_0_gram26_right_eq : splitChild? row21932Orientation.signs box21932_0_gram26_run64 0 0 2 4 (-70316899737720) true = box21932_0_gram26_right := by decide +kernel

private def box21932_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram26_left.bind (run row21932Orientation.signs 20 0xa096a9b5a05495436042a051946095baa5b9a586a186a9b58674a154954360727642405154214321))).map Grid.toRows)
private def box21932_0_gram27_run0 : Option (Grid 12) := box21932_0_gram27_run0Rows.map Grid.ofRows
private theorem box21932_0_gram27_run0_eq : (box21932_0_gram26_left.bind (run row21932Orientation.signs 20 0xa096a9b5a05495436042a051946095baa5b9a586a186a9b58674a154954360727642405154214321)) = box21932_0_gram27_run0 := by decide +kernel

private theorem box21932_0_gram27_run : box21932_0_gram26_left.bind (run row21932Orientation.signs 20 0xa096a9b5a05495436042a051946095baa5b9a586a186a9b58674a154954360727642405154214321) = box21932_0_gram27_run0 :=
  box21932_0_gram27_run0_eq

def box21932_0_gram27 : Tree 12 := .close 20 0xa096a9b5a05495436042a051946095baa5b9a586a186a9b58674a154954360727642405154214321
private theorem box21932_0_gram27_checked : box21932_0_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box21932_0_gram27_run (by decide +kernel)

private def box21932_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram26_right.bind (run row21932Orientation.signs 25 0xa9b595439460a94095baa5b9a586a086a9b5a06585a48674954390436072764270428432543282714051654154214321a940))).map Grid.toRows)
private def box21932_0_gram28_run0 : Option (Grid 12) := box21932_0_gram28_run0Rows.map Grid.ofRows
private theorem box21932_0_gram28_run0_eq : (box21932_0_gram26_right.bind (run row21932Orientation.signs 25 0xa9b595439460a94095baa5b9a586a086a9b5a06585a48674954390436072764270428432543282714051654154214321a940)) = box21932_0_gram28_run0 := by decide +kernel

private theorem box21932_0_gram28_run : box21932_0_gram26_right.bind (run row21932Orientation.signs 25 0xa9b595439460a94095baa5b9a586a086a9b5a06585a48674954390436072764270428432543282714051654154214321a940) = box21932_0_gram28_run0 :=
  box21932_0_gram28_run0_eq

def box21932_0_gram28 : Tree 12 := .close 25 0xa9b595439460a94095baa5b9a586a086a9b5a06585a48674954390436072764270428432543282714051654154214321a940
private theorem box21932_0_gram28_checked : box21932_0_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box21932_0_gram28_run (by decide +kernel)

def box21932_0_gram26 : Tree 12 := .split 88 0x95baa5b9a9b595baa5b9a9b595baa5b9a586a086a9b58674a940843095baa5b9a586a086a9b5853284328132803282718021a94095baa586a086a9b58674853284328132803282718021a940843095baa586a086a9b58674853284328132803282718021a9408430a586a0868674853284328132827180218430813282718021813282719543813282719460951091439043813282714051654194607164904361425432405154215321432150213210 2 4 (-70316899737720) box21932_0_gram27 box21932_0_gram28
private theorem box21932_0_gram26_checked : box21932_0_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box21932_0_gram26_run box21932_0_gram26_left_eq box21932_0_gram26_right_eq box21932_0_gram27_checked box21932_0_gram28_checked

def box21932_0_gram24 : Tree 12 := .split 10 0x9460405190436172764254324051543154214321 1 2 (60820908172956) box21932_0_gram25 box21932_0_gram26
private theorem box21932_0_gram24_checked : box21932_0_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box21932_0_gram24_run box21932_0_gram24_left_eq box21932_0_gram24_right_eq box21932_0_gram25_checked box21932_0_gram26_checked

def box21932_0_gram18 : Tree 12 := .split 8 0x32102153532132102153532150213210 2 4 (-81658304070482) box21932_0_gram19 box21932_0_gram24
private theorem box21932_0_gram18_checked : box21932_0_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box21932_0_gram18_run box21932_0_gram18_left_eq box21932_0_gram18_right_eq box21932_0_gram19_checked box21932_0_gram24_checked

private def box21932_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram17_right.bind (run row21932Orientation.signs 21 0x213032107532543281328271732153214321502121303210213032102130321043722130321021303210))).map Grid.toRows)
private def box21932_0_gram29_run0 : Option (Grid 12) := box21932_0_gram29_run0Rows.map Grid.ofRows
private theorem box21932_0_gram29_run0_eq : (box21932_0_gram17_right.bind (run row21932Orientation.signs 21 0x213032107532543281328271732153214321502121303210213032102130321043722130321021303210)) = box21932_0_gram29_run0 := by decide +kernel

private theorem box21932_0_gram29_run : box21932_0_gram17_right.bind (run row21932Orientation.signs 21 0x213032107532543281328271732153214321502121303210213032102130321043722130321021303210) = box21932_0_gram29_run0 :=
  box21932_0_gram29_run0_eq

private def box21932_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram29_run0 0 0 2 4 (-81658304070482) false).map Grid.toRows)
private def box21932_0_gram29_left : Option (Grid 12) := box21932_0_gram29_leftRows.map Grid.ofRows
private theorem box21932_0_gram29_left_eq : splitChild? row21932Orientation.signs box21932_0_gram29_run0 0 0 2 4 (-81658304070482) false = box21932_0_gram29_left := by decide +kernel

private def box21932_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram29_run0 0 0 2 4 (-81658304070482) true).map Grid.toRows)
private def box21932_0_gram29_right : Option (Grid 12) := box21932_0_gram29_rightRows.map Grid.ofRows
private theorem box21932_0_gram29_right_eq : splitChild? row21932Orientation.signs box21932_0_gram29_run0 0 0 2 4 (-81658304070482) true = box21932_0_gram29_right := by decide +kernel

private theorem box21932_0_gram30_run : box21932_0_gram29_left.bind (run row21932Orientation.signs 0 0x0) = box21932_0_gram29_left :=
  run_from_zero row21932Orientation.signs 0 box21932_0_gram29_left

private def box21932_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram29_left 0 0 2 4 (-92999708403244) false).map Grid.toRows)
private def box21932_0_gram30_left : Option (Grid 12) := box21932_0_gram30_leftRows.map Grid.ofRows
private theorem box21932_0_gram30_left_eq : splitChild? row21932Orientation.signs box21932_0_gram29_left 0 0 2 4 (-92999708403244) false = box21932_0_gram30_left := by decide +kernel

private def box21932_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram29_left 0 0 2 4 (-92999708403244) true).map Grid.toRows)
private def box21932_0_gram30_right : Option (Grid 12) := box21932_0_gram30_rightRows.map Grid.ofRows
private theorem box21932_0_gram30_right_eq : splitChild? row21932Orientation.signs box21932_0_gram29_left 0 0 2 4 (-92999708403244) true = box21932_0_gram30_right := by decide +kernel

private def box21932_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram30_left.bind (run row21932Orientation.signs 32 0xa396a9b5a674a753a342a532a96095baa5b9a9b5a674a274a753a253a532a96095baa5b9a086a9b5a253a53286718021a9409540a5b9a286a086a9b56172a5328132803286719571827197609460a9409540a0867164706486936072a3426142813280329871867182716190976094609160a274976470649163a743a24386726372617260727642734271427042403154214321))).map Grid.toRows)
private def box21932_0_gram31_run0 : Option (Grid 12) := box21932_0_gram31_run0Rows.map Grid.ofRows
private theorem box21932_0_gram31_run0_eq : (box21932_0_gram30_left.bind (run row21932Orientation.signs 32 0xa396a9b5a674a753a342a532a96095baa5b9a9b5a674a274a753a253a532a96095baa5b9a086a9b5a253a53286718021a9409540a5b9a286a086a9b56172a5328132803286719571827197609460a9409540a0867164706486936072a3426142813280329871867182716190976094609160a274976470649163a743a24386726372617260727642734271427042403154214321)) = box21932_0_gram31_run0 := by decide +kernel

private def box21932_0_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram31_run0.bind (run row21932Orientation.signs 32 0xa396a9b5a674a753a342a532a96095baa5b9a9b5a674a274a753a253a532a96095baa5b9a086a9b5a253a53286718021a9409540a5b9a286a086a9b56172a5328132803286719571827197609460a9409540a086))).map Grid.toRows)
private def box21932_0_gram31_run32 : Option (Grid 12) := box21932_0_gram31_run32Rows.map Grid.ofRows
private theorem box21932_0_gram31_run32_eq : (box21932_0_gram31_run0.bind (run row21932Orientation.signs 32 0xa396a9b5a674a753a342a532a96095baa5b9a9b5a674a274a753a253a532a96095baa5b9a086a9b5a253a53286718021a9409540a5b9a286a086a9b56172a5328132803286719571827197609460a9409540a086)) = box21932_0_gram31_run32 := by decide +kernel

private def box21932_0_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram31_run32.bind (run row21932Orientation.signs 10 0xa396a9b5a674a753a342a532a96095baa5b9a9b5))).map Grid.toRows)
private def box21932_0_gram31_run64 : Option (Grid 12) := box21932_0_gram31_run64Rows.map Grid.ofRows
private theorem box21932_0_gram31_run64_eq : (box21932_0_gram31_run32.bind (run row21932Orientation.signs 10 0xa396a9b5a674a753a342a532a96095baa5b9a9b5)) = box21932_0_gram31_run64 := by decide +kernel

private theorem box21932_0_gram31_run : box21932_0_gram30_left.bind (run row21932Orientation.signs 74 0xa396a9b5a674a753a342a532a96095baa5b9a9b5a674a274a753a253a532a96095baa5b9a086a9b5a253a53286718021a9409540a5b9a286a086a9b56172a5328132803286719571827197609460a9409540a0867164706486936072a3426142813280329871867182716190976094609160a274976470649163a743a24386726372617260727642734271427042403154214321) = box21932_0_gram31_run64 :=
  run_from_eq row21932Orientation.signs 32 42 0xa396a9b5a674a753a342a532a96095baa5b9a9b5a674a274a753a253a532a96095baa5b9a086a9b5a253a53286718021a9409540a5b9a286a086a9b56172a5328132803286719571827197609460a9409540a0867164706486936072a3426142813280329871867182716190976094609160a274976470649163a743a24386726372617260727642734271427042403154214321 box21932_0_gram31_run0_eq (run_from_eq row21932Orientation.signs 32 10 0xa396a9b5a674a753a342a532a96095baa5b9a9b5a674a274a753a253a532a96095baa5b9a086a9b5a253a53286718021a9409540a5b9a286a086a9b56172a5328132803286719571827197609460a9409540a086 box21932_0_gram31_run32_eq (box21932_0_gram31_run64_eq))

def box21932_0_gram31 : Tree 12 := .close 74 0xa396a9b5a674a753a342a532a96095baa5b9a9b5a674a274a753a253a532a96095baa5b9a086a9b5a253a53286718021a9409540a5b9a286a086a9b56172a5328132803286719571827197609460a9409540a0867164706486936072a3426142813280329871867182716190976094609160a274976470649163a743a24386726372617260727642734271427042403154214321
private theorem box21932_0_gram31_checked : box21932_0_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box21932_0_gram31_run (by decide +kernel)

private def box21932_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram30_right.bind (run row21932Orientation.signs 26 0xa9409571a186a0868693976298718671924071648693914397626142803294609240637261726072764273427042405154214321))).map Grid.toRows)
private def box21932_0_gram32_run0 : Option (Grid 12) := box21932_0_gram32_run0Rows.map Grid.ofRows
private theorem box21932_0_gram32_run0_eq : (box21932_0_gram30_right.bind (run row21932Orientation.signs 26 0xa9409571a186a0868693976298718671924071648693914397626142803294609240637261726072764273427042405154214321)) = box21932_0_gram32_run0 := by decide +kernel

private theorem box21932_0_gram32_run : box21932_0_gram30_right.bind (run row21932Orientation.signs 26 0xa9409571a186a0868693976298718671924071648693914397626142803294609240637261726072764273427042405154214321) = box21932_0_gram32_run0 :=
  box21932_0_gram32_run0_eq

private def box21932_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram32_run0 0 0 1 2 (86996262235487) false).map Grid.toRows)
private def box21932_0_gram32_left : Option (Grid 12) := box21932_0_gram32_leftRows.map Grid.ofRows
private theorem box21932_0_gram32_left_eq : splitChild? row21932Orientation.signs box21932_0_gram32_run0 0 0 1 2 (86996262235487) false = box21932_0_gram32_left := by decide +kernel

private def box21932_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram32_run0 0 0 1 2 (86996262235487) true).map Grid.toRows)
private def box21932_0_gram32_right : Option (Grid 12) := box21932_0_gram32_rightRows.map Grid.ofRows
private theorem box21932_0_gram32_right_eq : splitChild? row21932Orientation.signs box21932_0_gram32_run0 0 0 1 2 (86996262235487) true = box21932_0_gram32_right := by decide +kernel

private def box21932_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram32_left.bind (run row21932Orientation.signs 28 0x82a4a253a38284328271a251a5b9a586a186a9b5a2747164a1548693a7439543637265426142853281328271a54154217321532143213210))).map Grid.toRows)
private def box21932_0_gram33_run0 : Option (Grid 12) := box21932_0_gram33_run0Rows.map Grid.ofRows
private theorem box21932_0_gram33_run0_eq : (box21932_0_gram32_left.bind (run row21932Orientation.signs 28 0x82a4a253a38284328271a251a5b9a586a186a9b5a2747164a1548693a7439543637265426142853281328271a54154217321532143213210)) = box21932_0_gram33_run0 := by decide +kernel

private theorem box21932_0_gram33_run : box21932_0_gram32_left.bind (run row21932Orientation.signs 28 0x82a4a253a38284328271a251a5b9a586a186a9b5a2747164a1548693a7439543637265426142853281328271a54154217321532143213210) = box21932_0_gram33_run0 :=
  box21932_0_gram33_run0_eq

def box21932_0_gram33 : Tree 12 := .close 28 0x82a4a253a38284328271a251a5b9a586a186a9b5a2747164a1548693a7439543637265426142853281328271a54154217321532143213210
private theorem box21932_0_gram33_checked : box21932_0_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box21932_0_gram33_run (by decide +kernel)

private def box21932_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram32_right.bind (run row21932Orientation.signs 16 0x95baa5b9a9b5a574a5739573a743a34273427532542173215321432121303210))).map Grid.toRows)
private def box21932_0_gram34_run0 : Option (Grid 12) := box21932_0_gram34_run0Rows.map Grid.ofRows
private theorem box21932_0_gram34_run0_eq : (box21932_0_gram32_right.bind (run row21932Orientation.signs 16 0x95baa5b9a9b5a574a5739573a743a34273427532542173215321432121303210)) = box21932_0_gram34_run0 := by decide +kernel

private theorem box21932_0_gram34_run : box21932_0_gram32_right.bind (run row21932Orientation.signs 16 0x95baa5b9a9b5a574a5739573a743a34273427532542173215321432121303210) = box21932_0_gram34_run0 :=
  box21932_0_gram34_run0_eq

def box21932_0_gram34 : Tree 12 := .close 16 0x95baa5b9a9b5a574a5739573a743a34273427532542173215321432121303210
private theorem box21932_0_gram34_checked : box21932_0_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box21932_0_gram34_run (by decide +kernel)

def box21932_0_gram32 : Tree 12 := .split 26 0xa9409571a186a0868693976298718671924071648693914397626142803294609240637261726072764273427042405154214321 1 2 (86996262235487) box21932_0_gram33 box21932_0_gram34
private theorem box21932_0_gram32_checked : box21932_0_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box21932_0_gram32_run box21932_0_gram32_left_eq box21932_0_gram32_right_eq box21932_0_gram33_checked box21932_0_gram34_checked

def box21932_0_gram30 : Tree 12 := .split 0 0x0 2 4 (-92999708403244) box21932_0_gram31 box21932_0_gram32
private theorem box21932_0_gram30_checked : box21932_0_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box21932_0_gram30_run box21932_0_gram30_left_eq box21932_0_gram30_right_eq box21932_0_gram31_checked box21932_0_gram32_checked

private def box21932_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram29_right.bind (run row21932Orientation.signs 4 0x9460617276424021))).map Grid.toRows)
private def box21932_0_gram35_run0 : Option (Grid 12) := box21932_0_gram35_run0Rows.map Grid.ofRows
private theorem box21932_0_gram35_run0_eq : (box21932_0_gram29_right.bind (run row21932Orientation.signs 4 0x9460617276424021)) = box21932_0_gram35_run0 := by decide +kernel

private theorem box21932_0_gram35_run : box21932_0_gram29_right.bind (run row21932Orientation.signs 4 0x9460617276424021) = box21932_0_gram35_run0 :=
  box21932_0_gram35_run0_eq

private def box21932_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram35_run0 0 0 2 4 (-70316899737720) false).map Grid.toRows)
private def box21932_0_gram35_left : Option (Grid 12) := box21932_0_gram35_leftRows.map Grid.ofRows
private theorem box21932_0_gram35_left_eq : splitChild? row21932Orientation.signs box21932_0_gram35_run0 0 0 2 4 (-70316899737720) false = box21932_0_gram35_left := by decide +kernel

private def box21932_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram35_run0 0 0 2 4 (-70316899737720) true).map Grid.toRows)
private def box21932_0_gram35_right : Option (Grid 12) := box21932_0_gram35_rightRows.map Grid.ofRows
private theorem box21932_0_gram35_right_eq : splitChild? row21932Orientation.signs box21932_0_gram35_run0 0 0 2 4 (-70316899737720) true = box21932_0_gram35_right := by decide +kernel

private def box21932_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram35_left.bind (run row21932Orientation.signs 23 0xa940a186a0869871867180219143976281328271924094608674a2747164a7437642614260428432405154214321))).map Grid.toRows)
private def box21932_0_gram36_run0 : Option (Grid 12) := box21932_0_gram36_run0Rows.map Grid.ofRows
private theorem box21932_0_gram36_run0_eq : (box21932_0_gram35_left.bind (run row21932Orientation.signs 23 0xa940a186a0869871867180219143976281328271924094608674a2747164a7437642614260428432405154214321)) = box21932_0_gram36_run0 := by decide +kernel

private theorem box21932_0_gram36_run : box21932_0_gram35_left.bind (run row21932Orientation.signs 23 0xa940a186a0869871867180219143976281328271924094608674a2747164a7437642614260428432405154214321) = box21932_0_gram36_run0 :=
  box21932_0_gram36_run0_eq

private def box21932_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram36_run0 0 0 1 2 (86996262235487) false).map Grid.toRows)
private def box21932_0_gram36_left : Option (Grid 12) := box21932_0_gram36_leftRows.map Grid.ofRows
private theorem box21932_0_gram36_left_eq : splitChild? row21932Orientation.signs box21932_0_gram36_run0 0 0 1 2 (86996262235487) false = box21932_0_gram36_left := by decide +kernel

private def box21932_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram36_run0 0 0 1 2 (86996262235487) true).map Grid.toRows)
private def box21932_0_gram36_right : Option (Grid 12) := box21932_0_gram36_rightRows.map Grid.ofRows
private theorem box21932_0_gram36_right_eq : splitChild? row21932Orientation.signs box21932_0_gram36_run0 0 0 1 2 (86996262235487) true = box21932_0_gram36_right := by decide +kernel

private def box21932_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram36_left.bind (run row21932Orientation.signs 24 0x82a4a253a382a3428271a251a5b9a186a9b5a58486747164a15495436142853284328271a54195415421532143213210))).map Grid.toRows)
private def box21932_0_gram37_run0 : Option (Grid 12) := box21932_0_gram37_run0Rows.map Grid.ofRows
private theorem box21932_0_gram37_run0_eq : (box21932_0_gram36_left.bind (run row21932Orientation.signs 24 0x82a4a253a382a3428271a251a5b9a186a9b5a58486747164a15495436142853284328271a54195415421532143213210)) = box21932_0_gram37_run0 := by decide +kernel

private theorem box21932_0_gram37_run : box21932_0_gram36_left.bind (run row21932Orientation.signs 24 0x82a4a253a382a3428271a251a5b9a186a9b5a58486747164a15495436142853284328271a54195415421532143213210) = box21932_0_gram37_run0 :=
  box21932_0_gram37_run0_eq

def box21932_0_gram37 : Tree 12 := .close 24 0x82a4a253a382a3428271a251a5b9a186a9b5a58486747164a15495436142853284328271a54195415421532143213210
private theorem box21932_0_gram37_checked : box21932_0_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box21932_0_gram37_run (by decide +kernel)

private def box21932_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram36_right.bind (run row21932Orientation.signs 32 0xa253a243a382a3428271a25153214321a540a24021303210a5b9a186a086a9b5a065a5847164a1548693a573a743954363726542a34273426142604285327532843281328271405195415421732153214321502121303210))).map Grid.toRows)
private def box21932_0_gram38_run0 : Option (Grid 12) := box21932_0_gram38_run0Rows.map Grid.ofRows
private theorem box21932_0_gram38_run0_eq : (box21932_0_gram36_right.bind (run row21932Orientation.signs 32 0xa253a243a382a3428271a25153214321a540a24021303210a5b9a186a086a9b5a065a5847164a1548693a573a743954363726542a34273426142604285327532843281328271405195415421732153214321502121303210)) = box21932_0_gram38_run0 := by decide +kernel

private def box21932_0_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram38_run0.bind (run row21932Orientation.signs 12 0xa253a243a382a3428271a25153214321a540a24021303210))).map Grid.toRows)
private def box21932_0_gram38_run32 : Option (Grid 12) := box21932_0_gram38_run32Rows.map Grid.ofRows
private theorem box21932_0_gram38_run32_eq : (box21932_0_gram38_run0.bind (run row21932Orientation.signs 12 0xa253a243a382a3428271a25153214321a540a24021303210)) = box21932_0_gram38_run32 := by decide +kernel

private theorem box21932_0_gram38_run : box21932_0_gram36_right.bind (run row21932Orientation.signs 44 0xa253a243a382a3428271a25153214321a540a24021303210a5b9a186a086a9b5a065a5847164a1548693a573a743954363726542a34273426142604285327532843281328271405195415421732153214321502121303210) = box21932_0_gram38_run32 :=
  run_from_eq row21932Orientation.signs 32 12 0xa253a243a382a3428271a25153214321a540a24021303210a5b9a186a086a9b5a065a5847164a1548693a573a743954363726542a34273426142604285327532843281328271405195415421732153214321502121303210 box21932_0_gram38_run0_eq (box21932_0_gram38_run32_eq)

def box21932_0_gram38 : Tree 12 := .close 44 0xa253a243a382a3428271a25153214321a540a24021303210a5b9a186a086a9b5a065a5847164a1548693a573a743954363726542a34273426142604285327532843281328271405195415421732153214321502121303210
private theorem box21932_0_gram38_checked : box21932_0_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram36_right = true :=
  Tree.checkToFrom_close_eq box21932_0_gram38_run (by decide +kernel)

def box21932_0_gram36 : Tree 12 := .split 23 0xa940a186a0869871867180219143976281328271924094608674a2747164a7437642614260428432405154214321 1 2 (86996262235487) box21932_0_gram37 box21932_0_gram38
private theorem box21932_0_gram36_checked : box21932_0_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram35_left = true :=
  Tree.checkToFrom_split_eq box21932_0_gram36_run box21932_0_gram36_left_eq box21932_0_gram36_right_eq box21932_0_gram37_checked box21932_0_gram38_checked

private def box21932_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram35_right.bind (run row21932Orientation.signs 32 0x82a4a253a382a3428432a251a240a5b9a9b5a154a94095baa5b9a586a186a086a9b59543867185719460a94095baa586a086a9b5a065954390436072704285328132867185718271a0514051954165419460a940a586a186a086a154904360727042853254328132803286718571537182714051654194608674a2647164914390436072764273426142704284325432405154214321))).map Grid.toRows)
private def box21932_0_gram39_run0 : Option (Grid 12) := box21932_0_gram39_run0Rows.map Grid.ofRows
private theorem box21932_0_gram39_run0_eq : (box21932_0_gram35_right.bind (run row21932Orientation.signs 32 0x82a4a253a382a3428432a251a240a5b9a9b5a154a94095baa5b9a586a186a086a9b59543867185719460a94095baa586a086a9b5a065954390436072704285328132867185718271a0514051954165419460a940a586a186a086a154904360727042853254328132803286718571537182714051654194608674a2647164914390436072764273426142704284325432405154214321)) = box21932_0_gram39_run0 := by decide +kernel

private def box21932_0_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram39_run0.bind (run row21932Orientation.signs 32 0x82a4a253a382a3428432a251a240a5b9a9b5a154a94095baa5b9a586a186a086a9b59543867185719460a94095baa586a086a9b5a065954390436072704285328132867185718271a0514051954165419460a940a586))).map Grid.toRows)
private def box21932_0_gram39_run32 : Option (Grid 12) := box21932_0_gram39_run32Rows.map Grid.ofRows
private theorem box21932_0_gram39_run32_eq : (box21932_0_gram39_run0.bind (run row21932Orientation.signs 32 0x82a4a253a382a3428432a251a240a5b9a9b5a154a94095baa5b9a586a186a086a9b59543867185719460a94095baa586a086a9b5a065954390436072704285328132867185718271a0514051954165419460a940a586)) = box21932_0_gram39_run32 := by decide +kernel

private def box21932_0_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram39_run32.bind (run row21932Orientation.signs 11 0x82a4a253a382a3428432a251a240a5b9a9b5a154a940))).map Grid.toRows)
private def box21932_0_gram39_run64 : Option (Grid 12) := box21932_0_gram39_run64Rows.map Grid.ofRows
private theorem box21932_0_gram39_run64_eq : (box21932_0_gram39_run32.bind (run row21932Orientation.signs 11 0x82a4a253a382a3428432a251a240a5b9a9b5a154a940)) = box21932_0_gram39_run64 := by decide +kernel

private theorem box21932_0_gram39_run : box21932_0_gram35_right.bind (run row21932Orientation.signs 75 0x82a4a253a382a3428432a251a240a5b9a9b5a154a94095baa5b9a586a186a086a9b59543867185719460a94095baa586a086a9b5a065954390436072704285328132867185718271a0514051954165419460a940a586a186a086a154904360727042853254328132803286718571537182714051654194608674a2647164914390436072764273426142704284325432405154214321) = box21932_0_gram39_run64 :=
  run_from_eq row21932Orientation.signs 32 43 0x82a4a253a382a3428432a251a240a5b9a9b5a154a94095baa5b9a586a186a086a9b59543867185719460a94095baa586a086a9b5a065954390436072704285328132867185718271a0514051954165419460a940a586a186a086a154904360727042853254328132803286718571537182714051654194608674a2647164914390436072764273426142704284325432405154214321 box21932_0_gram39_run0_eq (run_from_eq row21932Orientation.signs 32 11 0x82a4a253a382a3428432a251a240a5b9a9b5a154a94095baa5b9a586a186a086a9b59543867185719460a94095baa586a086a9b5a065954390436072704285328132867185718271a0514051954165419460a940a586 box21932_0_gram39_run32_eq (box21932_0_gram39_run64_eq))

def box21932_0_gram39 : Tree 12 := .close 75 0x82a4a253a382a3428432a251a240a5b9a9b5a154a94095baa5b9a586a186a086a9b59543867185719460a94095baa586a086a9b5a065954390436072704285328132867185718271a0514051954165419460a940a586a186a086a154904360727042853254328132803286718571537182714051654194608674a2647164914390436072764273426142704284325432405154214321
private theorem box21932_0_gram39_checked : box21932_0_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box21932_0_gram39_run (by decide +kernel)

def box21932_0_gram35 : Tree 12 := .split 4 0x9460617276424021 2 4 (-70316899737720) box21932_0_gram36 box21932_0_gram39
private theorem box21932_0_gram35_checked : box21932_0_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box21932_0_gram35_run box21932_0_gram35_left_eq box21932_0_gram35_right_eq box21932_0_gram36_checked box21932_0_gram39_checked

def box21932_0_gram29 : Tree 12 := .split 21 0x213032107532543281328271732153214321502121303210213032102130321043722130321021303210 2 4 (-81658304070482) box21932_0_gram30 box21932_0_gram35
private theorem box21932_0_gram29_checked : box21932_0_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_0_gram29_run box21932_0_gram29_left_eq box21932_0_gram29_right_eq box21932_0_gram30_checked box21932_0_gram35_checked

def box21932_0_gram17 : Tree 12 := .split 2 0x70647642 1 2 (76634095005883) box21932_0_gram18 box21932_0_gram29
private theorem box21932_0_gram17_checked : box21932_0_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_0_gram17_run box21932_0_gram17_left_eq box21932_0_gram17_right_eq box21932_0_gram18_checked box21932_0_gram29_checked

private def box21932_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram16_right.bind (run row21932Orientation.signs 3 0x764242767642))).map Grid.toRows)
private def box21932_0_gram40_run0 : Option (Grid 12) := box21932_0_gram40_run0Rows.map Grid.ofRows
private theorem box21932_0_gram40_run0_eq : (box21932_0_gram16_right.bind (run row21932Orientation.signs 3 0x764242767642)) = box21932_0_gram40_run0 := by decide +kernel

private theorem box21932_0_gram40_run : box21932_0_gram16_right.bind (run row21932Orientation.signs 3 0x764242767642) = box21932_0_gram40_run0 :=
  box21932_0_gram40_run0_eq

def box21932_0_gram40 : Tree 12 := .close 3 0x764242767642
private theorem box21932_0_gram40_checked : box21932_0_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box21932_0_gram40_run (by decide +kernel)

def box21932_0_gram16 : Tree 12 := .split 0 0x0 2 4 (-58975495404958) box21932_0_gram17 box21932_0_gram40
theorem box21932_0_gram16_checked : box21932_0_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21932_0_gram16_run box21932_0_gram16_left_eq box21932_0_gram16_right_eq box21932_0_gram17_checked box21932_0_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
