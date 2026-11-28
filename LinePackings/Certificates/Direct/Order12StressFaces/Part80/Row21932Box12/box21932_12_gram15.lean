module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.Bounds

/-! # Gram checks for row 21932 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram14_left.bind (run row21932Orientation.signs 3 0x543143214372))).map Grid.toRows)
private def box21932_12_gram15_run0 : Option (Grid 12) := box21932_12_gram15_run0Rows.map Grid.ofRows
private theorem box21932_12_gram15_run0_eq : (box21932_12_gram14_left.bind (run row21932Orientation.signs 3 0x543143214372)) = box21932_12_gram15_run0 := by decide +kernel

private theorem box21932_12_gram15_run : box21932_12_gram14_left.bind (run row21932Orientation.signs 3 0x543143214372) = box21932_12_gram15_run0 :=
  box21932_12_gram15_run0_eq

private def box21932_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram15_run0 0 0 1 2 (70848703931598) false).map Grid.toRows)
private def box21932_12_gram15_left : Option (Grid 12) := box21932_12_gram15_leftRows.map Grid.ofRows
private theorem box21932_12_gram15_left_eq : splitChild? row21932Orientation.signs box21932_12_gram15_run0 0 0 1 2 (70848703931598) false = box21932_12_gram15_left := by decide +kernel

private def box21932_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram15_run0 0 0 1 2 (70848703931598) true).map Grid.toRows)
private def box21932_12_gram15_right : Option (Grid 12) := box21932_12_gram15_rightRows.map Grid.ofRows
private theorem box21932_12_gram15_right_eq : splitChild? row21932Orientation.signs box21932_12_gram15_run0 0 0 1 2 (70848703931598) true = box21932_12_gram15_right := by decide +kernel

private def box21932_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram15_left.bind (run row21932Orientation.signs 2 0x52105021))).map Grid.toRows)
private def box21932_12_gram16_run0 : Option (Grid 12) := box21932_12_gram16_run0Rows.map Grid.ofRows
private theorem box21932_12_gram16_run0_eq : (box21932_12_gram15_left.bind (run row21932Orientation.signs 2 0x52105021)) = box21932_12_gram16_run0 := by decide +kernel

private theorem box21932_12_gram16_run : box21932_12_gram15_left.bind (run row21932Orientation.signs 2 0x52105021) = box21932_12_gram16_run0 :=
  box21932_12_gram16_run0_eq

def box21932_12_gram16 : Tree 12 := .close 2 0x52105021
private theorem box21932_12_gram16_checked : box21932_12_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram16_run (by decide +kernel)

private def box21932_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram15_right.bind (run row21932Orientation.signs 3 0x403143213210))).map Grid.toRows)
private def box21932_12_gram17_run0 : Option (Grid 12) := box21932_12_gram17_run0Rows.map Grid.ofRows
private theorem box21932_12_gram17_run0_eq : (box21932_12_gram15_right.bind (run row21932Orientation.signs 3 0x403143213210)) = box21932_12_gram17_run0 := by decide +kernel

private theorem box21932_12_gram17_run : box21932_12_gram15_right.bind (run row21932Orientation.signs 3 0x403143213210) = box21932_12_gram17_run0 :=
  box21932_12_gram17_run0_eq

private def box21932_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram17_run0 0 0 2 4 (-96511716115454) false).map Grid.toRows)
private def box21932_12_gram17_left : Option (Grid 12) := box21932_12_gram17_leftRows.map Grid.ofRows
private theorem box21932_12_gram17_left_eq : splitChild? row21932Orientation.signs box21932_12_gram17_run0 0 0 2 4 (-96511716115454) false = box21932_12_gram17_left := by decide +kernel

private def box21932_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram17_run0 0 0 2 4 (-96511716115454) true).map Grid.toRows)
private def box21932_12_gram17_right : Option (Grid 12) := box21932_12_gram17_rightRows.map Grid.ofRows
private theorem box21932_12_gram17_right_eq : splitChild? row21932Orientation.signs box21932_12_gram17_run0 0 0 2 4 (-96511716115454) true = box21932_12_gram17_right := by decide +kernel

private def box21932_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram17_left.bind (run row21932Orientation.signs 12 0xa2749764716461429460a743617260727642714270424021))).map Grid.toRows)
private def box21932_12_gram18_run0 : Option (Grid 12) := box21932_12_gram18_run0Rows.map Grid.ofRows
private theorem box21932_12_gram18_run0_eq : (box21932_12_gram17_left.bind (run row21932Orientation.signs 12 0xa2749764716461429460a743617260727642714270424021)) = box21932_12_gram18_run0 := by decide +kernel

private theorem box21932_12_gram18_run : box21932_12_gram17_left.bind (run row21932Orientation.signs 12 0xa2749764716461429460a743617260727642714270424021) = box21932_12_gram18_run0 :=
  box21932_12_gram18_run0_eq

private def box21932_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram18_run0 0 0 1 2 (78468453228342) false).map Grid.toRows)
private def box21932_12_gram18_left : Option (Grid 12) := box21932_12_gram18_leftRows.map Grid.ofRows
private theorem box21932_12_gram18_left_eq : splitChild? row21932Orientation.signs box21932_12_gram18_run0 0 0 1 2 (78468453228342) false = box21932_12_gram18_left := by decide +kernel

private def box21932_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram18_run0 0 0 1 2 (78468453228342) true).map Grid.toRows)
private def box21932_12_gram18_right : Option (Grid 12) := box21932_12_gram18_rightRows.map Grid.ofRows
private theorem box21932_12_gram18_right_eq : splitChild? row21932Orientation.signs box21932_12_gram18_run0 0 0 1 2 (78468453228342) true = box21932_12_gram18_right := by decide +kernel

private def box21932_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram18_left.bind (run row21932Orientation.signs 32 0xa096a9b5a054a532a24095baa5b9a9b5a054a96095baa5b9a9b5a054a532a960a5b9a086a9b5869395436372a342a53280329871867182717321a960976094609510a674a274716486939163a743a243a043904363726072a34273426142a0427042542153214321502140213210))).map Grid.toRows)
private def box21932_12_gram19_run0 : Option (Grid 12) := box21932_12_gram19_run0Rows.map Grid.ofRows
private theorem box21932_12_gram19_run0_eq : (box21932_12_gram18_left.bind (run row21932Orientation.signs 32 0xa096a9b5a054a532a24095baa5b9a9b5a054a96095baa5b9a9b5a054a532a960a5b9a086a9b5869395436372a342a53280329871867182717321a960976094609510a674a274716486939163a743a243a043904363726072a34273426142a0427042542153214321502140213210)) = box21932_12_gram19_run0 := by decide +kernel

private def box21932_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram19_run0.bind (run row21932Orientation.signs 23 0xa096a9b5a054a532a24095baa5b9a9b5a054a96095baa5b9a9b5a054a532a960a5b9a086a9b5869395436372a342))).map Grid.toRows)
private def box21932_12_gram19_run32 : Option (Grid 12) := box21932_12_gram19_run32Rows.map Grid.ofRows
private theorem box21932_12_gram19_run32_eq : (box21932_12_gram19_run0.bind (run row21932Orientation.signs 23 0xa096a9b5a054a532a24095baa5b9a9b5a054a96095baa5b9a9b5a054a532a960a5b9a086a9b5869395436372a342)) = box21932_12_gram19_run32 := by decide +kernel

private theorem box21932_12_gram19_run : box21932_12_gram18_left.bind (run row21932Orientation.signs 55 0xa096a9b5a054a532a24095baa5b9a9b5a054a96095baa5b9a9b5a054a532a960a5b9a086a9b5869395436372a342a53280329871867182717321a960976094609510a674a274716486939163a743a243a043904363726072a34273426142a0427042542153214321502140213210) = box21932_12_gram19_run32 :=
  run_from_eq row21932Orientation.signs 32 23 0xa096a9b5a054a532a24095baa5b9a9b5a054a96095baa5b9a9b5a054a532a960a5b9a086a9b5869395436372a342a53280329871867182717321a960976094609510a674a274716486939163a743a243a043904363726072a34273426142a0427042542153214321502140213210 box21932_12_gram19_run0_eq (box21932_12_gram19_run32_eq)

def box21932_12_gram19 : Tree 12 := .close 55 0xa096a9b5a054a532a24095baa5b9a9b5a054a96095baa5b9a9b5a054a532a960a5b9a086a9b5869395436372a342a53280329871867182717321a960976094609510a674a274716486939163a743a243a043904363726072a34273426142a0427042542153214321502140213210
private theorem box21932_12_gram19_checked : box21932_12_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram19_run (by decide +kernel)

private def box21932_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram18_right.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a96095baa5b9a086a9b5803286718271a960a5b9a086a9b58132803286718271a960a5b9a086a9b586939573a53281328032987186718271a960a08697648693a3428132803298718671827197609460a674a274716486939163a743a243637260726142a042704275328132827140317321532143213210))).map Grid.toRows)
private def box21932_12_gram20_run0 : Option (Grid 12) := box21932_12_gram20_run0Rows.map Grid.ofRows
private theorem box21932_12_gram20_run0_eq : (box21932_12_gram18_right.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a96095baa5b9a086a9b5803286718271a960a5b9a086a9b58132803286718271a960a5b9a086a9b586939573a53281328032987186718271a960a08697648693a3428132803298718671827197609460a674a274716486939163a743a243637260726142a042704275328132827140317321532143213210)) = box21932_12_gram20_run0 := by decide +kernel

private def box21932_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram20_run0.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a96095baa5b9a086a9b5803286718271a960a5b9a086a9b58132803286718271a960a5b9a086a9b586939573a53281328032987186718271))).map Grid.toRows)
private def box21932_12_gram20_run32 : Option (Grid 12) := box21932_12_gram20_run32Rows.map Grid.ofRows
private theorem box21932_12_gram20_run32_eq : (box21932_12_gram20_run0.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a96095baa5b9a086a9b5803286718271a960a5b9a086a9b58132803286718271a960a5b9a086a9b586939573a53281328032987186718271)) = box21932_12_gram20_run32 := by decide +kernel

private def box21932_12_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram20_run32.bind (run row21932Orientation.signs 13 0x53baa5b9b3a9a396a9b595baa5b9a9b595baa5b9a9b595baa5b9))).map Grid.toRows)
private def box21932_12_gram20_run64 : Option (Grid 12) := box21932_12_gram20_run64Rows.map Grid.ofRows
private theorem box21932_12_gram20_run64_eq : (box21932_12_gram20_run32.bind (run row21932Orientation.signs 13 0x53baa5b9b3a9a396a9b595baa5b9a9b595baa5b9a9b595baa5b9)) = box21932_12_gram20_run64 := by decide +kernel

private theorem box21932_12_gram20_run : box21932_12_gram18_right.bind (run row21932Orientation.signs 77 0x53baa5b9b3a9a396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a96095baa5b9a086a9b5803286718271a960a5b9a086a9b58132803286718271a960a5b9a086a9b586939573a53281328032987186718271a960a08697648693a3428132803298718671827197609460a674a274716486939163a743a243637260726142a042704275328132827140317321532143213210) = box21932_12_gram20_run64 :=
  run_from_eq row21932Orientation.signs 32 45 0x53baa5b9b3a9a396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a96095baa5b9a086a9b5803286718271a960a5b9a086a9b58132803286718271a960a5b9a086a9b586939573a53281328032987186718271a960a08697648693a3428132803298718671827197609460a674a274716486939163a743a243637260726142a042704275328132827140317321532143213210 box21932_12_gram20_run0_eq (run_from_eq row21932Orientation.signs 32 13 0x53baa5b9b3a9a396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a96095baa5b9a086a9b5803286718271a960a5b9a086a9b58132803286718271a960a5b9a086a9b586939573a53281328032987186718271 box21932_12_gram20_run32_eq (box21932_12_gram20_run64_eq))

def box21932_12_gram20 : Tree 12 := .close 77 0x53baa5b9b3a9a396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a96095baa5b9a086a9b5803286718271a960a5b9a086a9b58132803286718271a960a5b9a086a9b586939573a53281328032987186718271a960a08697648693a3428132803298718671827197609460a674a274716486939163a743a243637260726142a042704275328132827140317321532143213210
private theorem box21932_12_gram20_checked : box21932_12_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram20_run (by decide +kernel)

def box21932_12_gram18 : Tree 12 := .split 12 0xa2749764716461429460a743617260727642714270424021 1 2 (78468453228342) box21932_12_gram19 box21932_12_gram20
private theorem box21932_12_gram18_checked : box21932_12_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram18_run box21932_12_gram18_left_eq box21932_12_gram18_right_eq box21932_12_gram19_checked box21932_12_gram20_checked

private def box21932_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram17_right.bind (run row21932Orientation.signs 18 0x976286717164924386726142a04282719460a274a7436172607276427342704243214021))).map Grid.toRows)
private def box21932_12_gram21_run0 : Option (Grid 12) := box21932_12_gram21_run0Rows.map Grid.ofRows
private theorem box21932_12_gram21_run0_eq : (box21932_12_gram17_right.bind (run row21932Orientation.signs 18 0x976286717164924386726142a04282719460a274a7436172607276427342704243214021)) = box21932_12_gram21_run0 := by decide +kernel

private theorem box21932_12_gram21_run : box21932_12_gram17_right.bind (run row21932Orientation.signs 18 0x976286717164924386726142a04282719460a274a7436172607276427342704243214021) = box21932_12_gram21_run0 :=
  box21932_12_gram21_run0_eq

private def box21932_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram21_run0 0 0 1 2 (78468453228342) false).map Grid.toRows)
private def box21932_12_gram21_left : Option (Grid 12) := box21932_12_gram21_leftRows.map Grid.ofRows
private theorem box21932_12_gram21_left_eq : splitChild? row21932Orientation.signs box21932_12_gram21_run0 0 0 1 2 (78468453228342) false = box21932_12_gram21_left := by decide +kernel

private def box21932_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram21_run0 0 0 1 2 (78468453228342) true).map Grid.toRows)
private def box21932_12_gram21_right : Option (Grid 12) := box21932_12_gram21_rightRows.map Grid.ofRows
private theorem box21932_12_gram21_right_eq : splitChild? row21932Orientation.signs box21932_12_gram21_run0 0 0 1 2 (78468453228342) true = box21932_12_gram21_right := by decide +kernel

private def box21932_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram21_left.bind (run row21932Orientation.signs 32 0xa096a9b5a054a532a25195baa5b9a587a9b5a674a274a154a342a142a732a960a24095baa5b9a587a9b5a674a274a054a73285328271a960a240a5b9a9b5a674a054a342a940a5b9a587a9b5a784a0548532843281328271a940a5b9a587a086a784849395438672a04285327532843281328032987186718271a9609460a9409510a086a674a2747164a743914390438672734261428132803282715421732153214321502140213210))).map Grid.toRows)
private def box21932_12_gram22_run0 : Option (Grid 12) := box21932_12_gram22_run0Rows.map Grid.ofRows
private theorem box21932_12_gram22_run0_eq : (box21932_12_gram21_left.bind (run row21932Orientation.signs 32 0xa096a9b5a054a532a25195baa5b9a587a9b5a674a274a154a342a142a732a960a24095baa5b9a587a9b5a674a274a054a73285328271a960a240a5b9a9b5a674a054a342a940a5b9a587a9b5a784a0548532843281328271a940a5b9a587a086a784849395438672a04285327532843281328032987186718271a9609460a9409510a086a674a2747164a743914390438672734261428132803282715421732153214321502140213210)) = box21932_12_gram22_run0 := by decide +kernel

private def box21932_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram22_run0.bind (run row21932Orientation.signs 32 0xa096a9b5a054a532a25195baa5b9a587a9b5a674a274a154a342a142a732a960a24095baa5b9a587a9b5a674a274a054a73285328271a960a240a5b9a9b5a674a054a342a940a5b9a587a9b5a784a0548532843281328271a940a5b9a587a086a784849395438672a042))).map Grid.toRows)
private def box21932_12_gram22_run32 : Option (Grid 12) := box21932_12_gram22_run32Rows.map Grid.ofRows
private theorem box21932_12_gram22_run32_eq : (box21932_12_gram22_run0.bind (run row21932Orientation.signs 32 0xa096a9b5a054a532a25195baa5b9a587a9b5a674a274a154a342a142a732a960a24095baa5b9a587a9b5a674a274a054a73285328271a960a240a5b9a9b5a674a054a342a940a5b9a587a9b5a784a0548532843281328271a940a5b9a587a086a784849395438672a042)) = box21932_12_gram22_run32 := by decide +kernel

private def box21932_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram22_run32.bind (run row21932Orientation.signs 21 0xa096a9b5a054a532a25195baa5b9a587a9b5a674a274a154a342a142a732a960a24095baa5b9a587a9b5))).map Grid.toRows)
private def box21932_12_gram22_run64 : Option (Grid 12) := box21932_12_gram22_run64Rows.map Grid.ofRows
private theorem box21932_12_gram22_run64_eq : (box21932_12_gram22_run32.bind (run row21932Orientation.signs 21 0xa096a9b5a054a532a25195baa5b9a587a9b5a674a274a154a342a142a732a960a24095baa5b9a587a9b5)) = box21932_12_gram22_run64 := by decide +kernel

private theorem box21932_12_gram22_run : box21932_12_gram21_left.bind (run row21932Orientation.signs 85 0xa096a9b5a054a532a25195baa5b9a587a9b5a674a274a154a342a142a732a960a24095baa5b9a587a9b5a674a274a054a73285328271a960a240a5b9a9b5a674a054a342a940a5b9a587a9b5a784a0548532843281328271a940a5b9a587a086a784849395438672a04285327532843281328032987186718271a9609460a9409510a086a674a2747164a743914390438672734261428132803282715421732153214321502140213210) = box21932_12_gram22_run64 :=
  run_from_eq row21932Orientation.signs 32 53 0xa096a9b5a054a532a25195baa5b9a587a9b5a674a274a154a342a142a732a960a24095baa5b9a587a9b5a674a274a054a73285328271a960a240a5b9a9b5a674a054a342a940a5b9a587a9b5a784a0548532843281328271a940a5b9a587a086a784849395438672a04285327532843281328032987186718271a9609460a9409510a086a674a2747164a743914390438672734261428132803282715421732153214321502140213210 box21932_12_gram22_run0_eq (run_from_eq row21932Orientation.signs 32 21 0xa096a9b5a054a532a25195baa5b9a587a9b5a674a274a154a342a142a732a960a24095baa5b9a587a9b5a674a274a054a73285328271a960a240a5b9a9b5a674a054a342a940a5b9a587a9b5a784a0548532843281328271a940a5b9a587a086a784849395438672a042 box21932_12_gram22_run32_eq (box21932_12_gram22_run64_eq))

def box21932_12_gram22 : Tree 12 := .close 85 0xa096a9b5a054a532a25195baa5b9a587a9b5a674a274a154a342a142a732a960a24095baa5b9a587a9b5a674a274a054a73285328271a960a240a5b9a9b5a674a054a342a940a5b9a587a9b5a784a0548532843281328271a940a5b9a587a086a784849395438672a04285327532843281328032987186718271a9609460a9409510a086a674a2747164a743914390438672734261428132803282715421732153214321502140213210
private theorem box21932_12_gram22_checked : box21932_12_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram22_run (by decide +kernel)

private def box21932_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram21_right.bind (run row21932Orientation.signs 24 0xa960a086a5328032867182719460a674a274a743a2439043a34273427142614281328271732153214321502140213210))).map Grid.toRows)
private def box21932_12_gram23_run0 : Option (Grid 12) := box21932_12_gram23_run0Rows.map Grid.ofRows
private theorem box21932_12_gram23_run0_eq : (box21932_12_gram21_right.bind (run row21932Orientation.signs 24 0xa960a086a5328032867182719460a674a274a743a2439043a34273427142614281328271732153214321502140213210)) = box21932_12_gram23_run0 := by decide +kernel

private theorem box21932_12_gram23_run : box21932_12_gram21_right.bind (run row21932Orientation.signs 24 0xa960a086a5328032867182719460a674a274a743a2439043a34273427142614281328271732153214321502140213210) = box21932_12_gram23_run0 :=
  box21932_12_gram23_run0_eq

private def box21932_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram23_run0 0 0 2 4 (-91517176498955) false).map Grid.toRows)
private def box21932_12_gram23_left : Option (Grid 12) := box21932_12_gram23_leftRows.map Grid.ofRows
private theorem box21932_12_gram23_left_eq : splitChild? row21932Orientation.signs box21932_12_gram23_run0 0 0 2 4 (-91517176498955) false = box21932_12_gram23_left := by decide +kernel

private def box21932_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram23_run0 0 0 2 4 (-91517176498955) true).map Grid.toRows)
private def box21932_12_gram23_right : Option (Grid 12) := box21932_12_gram23_rightRows.map Grid.ofRows
private theorem box21932_12_gram23_right_eq : splitChild? row21932Orientation.signs box21932_12_gram23_run0 0 0 2 4 (-91517176498955) true = box21932_12_gram23_right := by decide +kernel

private def box21932_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram23_left.bind (run row21932Orientation.signs 29 0xa096a9b5a05495baa5b9a9b595739543a5327532a96097609460a5b9a086a9b5a674a2749543a243904360727642a34273427042542143214021))).map Grid.toRows)
private def box21932_12_gram24_run0 : Option (Grid 12) := box21932_12_gram24_run0Rows.map Grid.ofRows
private theorem box21932_12_gram24_run0_eq : (box21932_12_gram23_left.bind (run row21932Orientation.signs 29 0xa096a9b5a05495baa5b9a9b595739543a5327532a96097609460a5b9a086a9b5a674a2749543a243904360727642a34273427042542143214021)) = box21932_12_gram24_run0 := by decide +kernel

private theorem box21932_12_gram24_run : box21932_12_gram23_left.bind (run row21932Orientation.signs 29 0xa096a9b5a05495baa5b9a9b595739543a5327532a96097609460a5b9a086a9b5a674a2749543a243904360727642a34273427042542143214021) = box21932_12_gram24_run0 :=
  box21932_12_gram24_run0_eq

def box21932_12_gram24 : Tree 12 := .close 29 0xa096a9b5a05495baa5b9a9b595739543a5327532a96097609460a5b9a086a9b5a674a2749543a243904360727642a34273427042542143214021
private theorem box21932_12_gram24_checked : box21932_12_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram24_run (by decide +kernel)

private def box21932_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram23_right.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a0549543a532a960946095baa5b9a9b5a05495439043a342a532a9609460a5b9a086a9b5a674a2749543a2439043867260727642a3427042542143214021))).map Grid.toRows)
private def box21932_12_gram25_run0 : Option (Grid 12) := box21932_12_gram25_run0Rows.map Grid.ofRows
private theorem box21932_12_gram25_run0_eq : (box21932_12_gram23_right.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a0549543a532a960946095baa5b9a9b5a05495439043a342a532a9609460a5b9a086a9b5a674a2749543a2439043867260727642a3427042542143214021)) = box21932_12_gram25_run0 := by decide +kernel

private def box21932_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram25_run0.bind (run row21932Orientation.signs 3 0x40a990a6a096))).map Grid.toRows)
private def box21932_12_gram25_run32 : Option (Grid 12) := box21932_12_gram25_run32Rows.map Grid.ofRows
private theorem box21932_12_gram25_run32_eq : (box21932_12_gram25_run0.bind (run row21932Orientation.signs 3 0x40a990a6a096)) = box21932_12_gram25_run32 := by decide +kernel

private theorem box21932_12_gram25_run : box21932_12_gram23_right.bind (run row21932Orientation.signs 35 0x40a990a6a096a9b5a0549543a532a960946095baa5b9a9b5a05495439043a342a532a9609460a5b9a086a9b5a674a2749543a2439043867260727642a3427042542143214021) = box21932_12_gram25_run32 :=
  run_from_eq row21932Orientation.signs 32 3 0x40a990a6a096a9b5a0549543a532a960946095baa5b9a9b5a05495439043a342a532a9609460a5b9a086a9b5a674a2749543a2439043867260727642a3427042542143214021 box21932_12_gram25_run0_eq (box21932_12_gram25_run32_eq)

def box21932_12_gram25 : Tree 12 := .close 35 0x40a990a6a096a9b5a0549543a532a960946095baa5b9a9b5a05495439043a342a532a9609460a5b9a086a9b5a674a2749543a2439043867260727642a3427042542143214021
private theorem box21932_12_gram25_checked : box21932_12_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram25_run (by decide +kernel)

def box21932_12_gram23 : Tree 12 := .split 24 0xa960a086a5328032867182719460a674a274a743a2439043a34273427142614281328271732153214321502140213210 2 4 (-91517176498955) box21932_12_gram24 box21932_12_gram25
private theorem box21932_12_gram23_checked : box21932_12_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram23_run box21932_12_gram23_left_eq box21932_12_gram23_right_eq box21932_12_gram24_checked box21932_12_gram25_checked

def box21932_12_gram21 : Tree 12 := .split 18 0x976286717164924386726142a04282719460a274a7436172607276427342704243214021 1 2 (78468453228342) box21932_12_gram22 box21932_12_gram23
private theorem box21932_12_gram21_checked : box21932_12_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram21_run box21932_12_gram21_left_eq box21932_12_gram21_right_eq box21932_12_gram22_checked box21932_12_gram23_checked

def box21932_12_gram17 : Tree 12 := .split 3 0x403143213210 2 4 (-96511716115454) box21932_12_gram18 box21932_12_gram21
private theorem box21932_12_gram17_checked : box21932_12_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram17_run box21932_12_gram17_left_eq box21932_12_gram17_right_eq box21932_12_gram18_checked box21932_12_gram21_checked

def box21932_12_gram15 : Tree 12 := .split 3 0x543143214372 1 2 (70848703931598) box21932_12_gram16 box21932_12_gram17
theorem box21932_12_gram15_checked : box21932_12_gram15.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram15_run box21932_12_gram15_left_eq box21932_12_gram15_right_eq box21932_12_gram16_checked box21932_12_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
