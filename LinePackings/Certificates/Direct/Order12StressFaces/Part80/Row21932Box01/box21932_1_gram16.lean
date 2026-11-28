module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box01.Bounds

/-! # Gram checks for row 21932 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram0_right.bind (run row21932Orientation.signs 10 0x8271213032102153213032102153213032102153))).map Grid.toRows)
private def box21932_1_gram16_run0 : Option (Grid 12) := box21932_1_gram16_run0Rows.map Grid.ofRows
private theorem box21932_1_gram16_run0_eq : (box21932_1_gram0_right.bind (run row21932Orientation.signs 10 0x8271213032102153213032102153213032102153)) = box21932_1_gram16_run0 := by decide +kernel

private theorem box21932_1_gram16_run : box21932_1_gram0_right.bind (run row21932Orientation.signs 10 0x8271213032102153213032102153213032102153) = box21932_1_gram16_run0 :=
  box21932_1_gram16_run0_eq

private def box21932_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram16_run0 0 0 2 4 (-59695602863067) false).map Grid.toRows)
private def box21932_1_gram16_left : Option (Grid 12) := box21932_1_gram16_leftRows.map Grid.ofRows
private theorem box21932_1_gram16_left_eq : splitChild? row21932Orientation.signs box21932_1_gram16_run0 0 0 2 4 (-59695602863067) false = box21932_1_gram16_left := by decide +kernel

private def box21932_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram16_run0 0 0 2 4 (-59695602863067) true).map Grid.toRows)
private def box21932_1_gram16_right : Option (Grid 12) := box21932_1_gram16_rightRows.map Grid.ofRows
private theorem box21932_1_gram16_right_eq : splitChild? row21932Orientation.signs box21932_1_gram16_run0 0 0 2 4 (-59695602863067) true = box21932_1_gram16_right := by decide +kernel

private def box21932_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram16_left.bind (run row21932Orientation.signs 2 0x70647642))).map Grid.toRows)
private def box21932_1_gram17_run0 : Option (Grid 12) := box21932_1_gram17_run0Rows.map Grid.ofRows
private theorem box21932_1_gram17_run0_eq : (box21932_1_gram16_left.bind (run row21932Orientation.signs 2 0x70647642)) = box21932_1_gram17_run0 := by decide +kernel

private theorem box21932_1_gram17_run : box21932_1_gram16_left.bind (run row21932Orientation.signs 2 0x70647642) = box21932_1_gram17_run0 :=
  box21932_1_gram17_run0_eq

private def box21932_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram17_run0 0 0 1 2 (77388515825662) false).map Grid.toRows)
private def box21932_1_gram17_left : Option (Grid 12) := box21932_1_gram17_leftRows.map Grid.ofRows
private theorem box21932_1_gram17_left_eq : splitChild? row21932Orientation.signs box21932_1_gram17_run0 0 0 1 2 (77388515825662) false = box21932_1_gram17_left := by decide +kernel

private def box21932_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram17_run0 0 0 1 2 (77388515825662) true).map Grid.toRows)
private def box21932_1_gram17_right : Option (Grid 12) := box21932_1_gram17_rightRows.map Grid.ofRows
private theorem box21932_1_gram17_right_eq : splitChild? row21932Orientation.signs box21932_1_gram17_run0 0 0 1 2 (77388515825662) true = box21932_1_gram17_right := by decide +kernel

private def box21932_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram17_left.bind (run row21932Orientation.signs 12 0x215353213210215353213210215343818421532150213210))).map Grid.toRows)
private def box21932_1_gram18_run0 : Option (Grid 12) := box21932_1_gram18_run0Rows.map Grid.ofRows
private theorem box21932_1_gram18_run0_eq : (box21932_1_gram17_left.bind (run row21932Orientation.signs 12 0x215353213210215353213210215343818421532150213210)) = box21932_1_gram18_run0 := by decide +kernel

private theorem box21932_1_gram18_run : box21932_1_gram17_left.bind (run row21932Orientation.signs 12 0x215353213210215353213210215343818421532150213210) = box21932_1_gram18_run0 :=
  box21932_1_gram18_run0_eq

private def box21932_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram18_run0 0 0 2 4 (-82203037179780) false).map Grid.toRows)
private def box21932_1_gram18_left : Option (Grid 12) := box21932_1_gram18_leftRows.map Grid.ofRows
private theorem box21932_1_gram18_left_eq : splitChild? row21932Orientation.signs box21932_1_gram18_run0 0 0 2 4 (-82203037179780) false = box21932_1_gram18_left := by decide +kernel

private def box21932_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram18_run0 0 0 2 4 (-82203037179780) true).map Grid.toRows)
private def box21932_1_gram18_right : Option (Grid 12) := box21932_1_gram18_rightRows.map Grid.ofRows
private theorem box21932_1_gram18_right_eq : splitChild? row21932Orientation.signs box21932_1_gram18_run0 0 0 2 4 (-82203037179780) true = box21932_1_gram18_right := by decide +kernel

private def box21932_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram18_left.bind (run row21932Orientation.signs 9 0x716461429460617260727642704254324321))).map Grid.toRows)
private def box21932_1_gram19_run0 : Option (Grid 12) := box21932_1_gram19_run0Rows.map Grid.ofRows
private theorem box21932_1_gram19_run0_eq : (box21932_1_gram18_left.bind (run row21932Orientation.signs 9 0x716461429460617260727642704254324321)) = box21932_1_gram19_run0 := by decide +kernel

private theorem box21932_1_gram19_run : box21932_1_gram18_left.bind (run row21932Orientation.signs 9 0x716461429460617260727642704254324321) = box21932_1_gram19_run0 :=
  box21932_1_gram19_run0_eq

private def box21932_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram19_run0 0 0 1 2 (61636226976986) false).map Grid.toRows)
private def box21932_1_gram19_left : Option (Grid 12) := box21932_1_gram19_leftRows.map Grid.ofRows
private theorem box21932_1_gram19_left_eq : splitChild? row21932Orientation.signs box21932_1_gram19_run0 0 0 1 2 (61636226976986) false = box21932_1_gram19_left := by decide +kernel

private def box21932_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram19_run0 0 0 1 2 (61636226976986) true).map Grid.toRows)
private def box21932_1_gram19_right : Option (Grid 12) := box21932_1_gram19_rightRows.map Grid.ofRows
private theorem box21932_1_gram19_right_eq : splitChild? row21932Orientation.signs box21932_1_gram19_run0 0 0 1 2 (61636226976986) true = box21932_1_gram19_right := by decide +kernel

private def box21932_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram19_left.bind (run row21932Orientation.signs 32 0xa5b9a9b5a58495438532843282714351542153214321a960946021503210a586a0868674716421539043617260726142853284328132803282714351325140516541543154215321432170215021))).map Grid.toRows)
private def box21932_1_gram20_run0 : Option (Grid 12) := box21932_1_gram20_run0Rows.map Grid.ofRows
private theorem box21932_1_gram20_run0_eq : (box21932_1_gram19_left.bind (run row21932Orientation.signs 32 0xa5b9a9b5a58495438532843282714351542153214321a960946021503210a586a0868674716421539043617260726142853284328132803282714351325140516541543154215321432170215021)) = box21932_1_gram20_run0 := by decide +kernel

private def box21932_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram20_run0.bind (run row21932Orientation.signs 7 0xa5b9a9b5a5849543853284328271))).map Grid.toRows)
private def box21932_1_gram20_run32 : Option (Grid 12) := box21932_1_gram20_run32Rows.map Grid.ofRows
private theorem box21932_1_gram20_run32_eq : (box21932_1_gram20_run0.bind (run row21932Orientation.signs 7 0xa5b9a9b5a5849543853284328271)) = box21932_1_gram20_run32 := by decide +kernel

private theorem box21932_1_gram20_run : box21932_1_gram19_left.bind (run row21932Orientation.signs 39 0xa5b9a9b5a58495438532843282714351542153214321a960946021503210a586a0868674716421539043617260726142853284328132803282714351325140516541543154215321432170215021) = box21932_1_gram20_run32 :=
  run_from_eq row21932Orientation.signs 32 7 0xa5b9a9b5a58495438532843282714351542153214321a960946021503210a586a0868674716421539043617260726142853284328132803282714351325140516541543154215321432170215021 box21932_1_gram20_run0_eq (box21932_1_gram20_run32_eq)

def box21932_1_gram20 : Tree 12 := .close 39 0xa5b9a9b5a58495438532843282714351542153214321a960946021503210a586a0868674716421539043617260726142853284328132803282714351325140516541543154215321432170215021
private theorem box21932_1_gram20_checked : box21932_1_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram20_run (by decide +kernel)

private def box21932_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram19_right.bind (run row21932Orientation.signs 30 0x607297627532813297819871827173218132827170219240716491436172976281328271946071649243904361726142405154215321432150213210))).map Grid.toRows)
private def box21932_1_gram21_run0 : Option (Grid 12) := box21932_1_gram21_run0Rows.map Grid.ofRows
private theorem box21932_1_gram21_run0_eq : (box21932_1_gram19_right.bind (run row21932Orientation.signs 30 0x607297627532813297819871827173218132827170219240716491436172976281328271946071649243904361726142405154215321432150213210)) = box21932_1_gram21_run0 := by decide +kernel

private theorem box21932_1_gram21_run : box21932_1_gram19_right.bind (run row21932Orientation.signs 30 0x607297627532813297819871827173218132827170219240716491436172976281328271946071649243904361726142405154215321432150213210) = box21932_1_gram21_run0 :=
  box21932_1_gram21_run0_eq

private def box21932_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram21_run0 0 0 2 4 (-93456754338137) false).map Grid.toRows)
private def box21932_1_gram21_left : Option (Grid 12) := box21932_1_gram21_leftRows.map Grid.ofRows
private theorem box21932_1_gram21_left_eq : splitChild? row21932Orientation.signs box21932_1_gram21_run0 0 0 2 4 (-93456754338137) false = box21932_1_gram21_left := by decide +kernel

private def box21932_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram21_run0 0 0 2 4 (-93456754338137) true).map Grid.toRows)
private def box21932_1_gram21_right : Option (Grid 12) := box21932_1_gram21_rightRows.map Grid.ofRows
private theorem box21932_1_gram21_right_eq : splitChild? row21932Orientation.signs box21932_1_gram21_run0 0 0 2 4 (-93456754338137) true = box21932_1_gram21_right := by decide +kernel

private def box21932_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram21_left.bind (run row21932Orientation.signs 32 0xa9b5a974a7539543a382978198718271946095baa5b9a586a9b5a674a274716486939083a253a74395439143a3826572637261726072a342853275328132803298718671957182717321a9609460a586a086a674a2747164706486939083a743a24386726372617260729762764265427342614270428532813280329871827154214321802140219240))).map Grid.toRows)
private def box21932_1_gram22_run0 : Option (Grid 12) := box21932_1_gram22_run0Rows.map Grid.ofRows
private theorem box21932_1_gram22_run0_eq : (box21932_1_gram21_left.bind (run row21932Orientation.signs 32 0xa9b5a974a7539543a382978198718271946095baa5b9a586a9b5a674a274716486939083a253a74395439143a3826572637261726072a342853275328132803298718671957182717321a9609460a586a086a674a2747164706486939083a743a24386726372617260729762764265427342614270428532813280329871827154214321802140219240)) = box21932_1_gram22_run0 := by decide +kernel

private def box21932_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram22_run0.bind (run row21932Orientation.signs 32 0xa9b5a974a7539543a382978198718271946095baa5b9a586a9b5a674a274716486939083a253a74395439143a3826572637261726072a342853275328132803298718671957182717321))).map Grid.toRows)
private def box21932_1_gram22_run32 : Option (Grid 12) := box21932_1_gram22_run32Rows.map Grid.ofRows
private theorem box21932_1_gram22_run32_eq : (box21932_1_gram22_run0.bind (run row21932Orientation.signs 32 0xa9b5a974a7539543a382978198718271946095baa5b9a586a9b5a674a274716486939083a253a74395439143a3826572637261726072a342853275328132803298718671957182717321)) = box21932_1_gram22_run32 := by decide +kernel

private def box21932_1_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram22_run32.bind (run row21932Orientation.signs 5 0xa9b5a974a7539543a382))).map Grid.toRows)
private def box21932_1_gram22_run64 : Option (Grid 12) := box21932_1_gram22_run64Rows.map Grid.ofRows
private theorem box21932_1_gram22_run64_eq : (box21932_1_gram22_run32.bind (run row21932Orientation.signs 5 0xa9b5a974a7539543a382)) = box21932_1_gram22_run64 := by decide +kernel

private theorem box21932_1_gram22_run : box21932_1_gram21_left.bind (run row21932Orientation.signs 69 0xa9b5a974a7539543a382978198718271946095baa5b9a586a9b5a674a274716486939083a253a74395439143a3826572637261726072a342853275328132803298718671957182717321a9609460a586a086a674a2747164706486939083a743a24386726372617260729762764265427342614270428532813280329871827154214321802140219240) = box21932_1_gram22_run64 :=
  run_from_eq row21932Orientation.signs 32 37 0xa9b5a974a7539543a382978198718271946095baa5b9a586a9b5a674a274716486939083a253a74395439143a3826572637261726072a342853275328132803298718671957182717321a9609460a586a086a674a2747164706486939083a743a24386726372617260729762764265427342614270428532813280329871827154214321802140219240 box21932_1_gram22_run0_eq (run_from_eq row21932Orientation.signs 32 5 0xa9b5a974a7539543a382978198718271946095baa5b9a586a9b5a674a274716486939083a253a74395439143a3826572637261726072a342853275328132803298718671957182717321 box21932_1_gram22_run32_eq (box21932_1_gram22_run64_eq))

def box21932_1_gram22 : Tree 12 := .close 69 0xa9b5a974a7539543a382978198718271946095baa5b9a586a9b5a674a274716486939083a253a74395439143a3826572637261726072a342853275328132803298718671957182717321a9609460a586a086a674a2747164706486939083a743a24386726372617260729762764265427342614270428532813280329871827154214321802140219240
private theorem box21932_1_gram22_checked : box21932_1_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram22_run (by decide +kernel)

private def box21932_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram21_right.bind (run row21932Orientation.signs 32 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a2848674716495436172a3428532843281328671827165419460a9409510a586a086a2747164a15486939043867263726072764265427342614270428532813280329871827140515421432180219460))).map Grid.toRows)
private def box21932_1_gram23_run0 : Option (Grid 12) := box21932_1_gram23_run0Rows.map Grid.ofRows
private theorem box21932_1_gram23_run0_eq : (box21932_1_gram21_right.bind (run row21932Orientation.signs 32 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a2848674716495436172a3428532843281328671827165419460a9409510a586a086a2747164a15486939043867263726072764265427342614270428532813280329871827140515421432180219460)) = box21932_1_gram23_run0 := by decide +kernel

private def box21932_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram23_run0.bind (run row21932Orientation.signs 19 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a2848674716495436172a34285328432))).map Grid.toRows)
private def box21932_1_gram23_run32 : Option (Grid 12) := box21932_1_gram23_run32Rows.map Grid.ofRows
private theorem box21932_1_gram23_run32_eq : (box21932_1_gram23_run0.bind (run row21932Orientation.signs 19 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a2848674716495436172a34285328432)) = box21932_1_gram23_run32 := by decide +kernel

private theorem box21932_1_gram23_run : box21932_1_gram21_right.bind (run row21932Orientation.signs 51 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a2848674716495436172a3428532843281328671827165419460a9409510a586a086a2747164a15486939043867263726072764265427342614270428532813280329871827140515421432180219460) = box21932_1_gram23_run32 :=
  run_from_eq row21932Orientation.signs 32 19 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a2848674716495436172a3428532843281328671827165419460a9409510a586a086a2747164a15486939043867263726072764265427342614270428532813280329871827140515421432180219460 box21932_1_gram23_run0_eq (box21932_1_gram23_run32_eq)

def box21932_1_gram23 : Tree 12 := .close 51 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a2848674716495436172a3428532843281328671827165419460a9409510a586a086a2747164a15486939043867263726072764265427342614270428532813280329871827140515421432180219460
private theorem box21932_1_gram23_checked : box21932_1_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box21932_1_gram23_run (by decide +kernel)

def box21932_1_gram21 : Tree 12 := .split 30 0x607297627532813297819871827173218132827170219240716491436172976281328271946071649243904361726142405154215321432150213210 2 4 (-93456754338137) box21932_1_gram22 box21932_1_gram23
private theorem box21932_1_gram21_checked : box21932_1_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_1_gram21_run box21932_1_gram21_left_eq box21932_1_gram21_right_eq box21932_1_gram22_checked box21932_1_gram23_checked

def box21932_1_gram19 : Tree 12 := .split 9 0x716461429460617260727642704254324321 1 2 (61636226976986) box21932_1_gram20 box21932_1_gram21
private theorem box21932_1_gram19_checked : box21932_1_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box21932_1_gram19_run box21932_1_gram19_left_eq box21932_1_gram19_right_eq box21932_1_gram20_checked box21932_1_gram21_checked

private def box21932_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram18_right.bind (run row21932Orientation.signs 12 0x946071649043614243514051617260727642704254324321))).map Grid.toRows)
private def box21932_1_gram24_run0 : Option (Grid 12) := box21932_1_gram24_run0Rows.map Grid.ofRows
private theorem box21932_1_gram24_run0_eq : (box21932_1_gram18_right.bind (run row21932Orientation.signs 12 0x946071649043614243514051617260727642704254324321)) = box21932_1_gram24_run0 := by decide +kernel

private theorem box21932_1_gram24_run : box21932_1_gram18_right.bind (run row21932Orientation.signs 12 0x946071649043614243514051617260727642704254324321) = box21932_1_gram24_run0 :=
  box21932_1_gram24_run0_eq

private def box21932_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram24_run0 0 0 1 2 (61636226976986) false).map Grid.toRows)
private def box21932_1_gram24_left : Option (Grid 12) := box21932_1_gram24_leftRows.map Grid.ofRows
private theorem box21932_1_gram24_left_eq : splitChild? row21932Orientation.signs box21932_1_gram24_run0 0 0 1 2 (61636226976986) false = box21932_1_gram24_left := by decide +kernel

private def box21932_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram24_run0 0 0 1 2 (61636226976986) true).map Grid.toRows)
private def box21932_1_gram24_right : Option (Grid 12) := box21932_1_gram24_rightRows.map Grid.ofRows
private theorem box21932_1_gram24_right_eq : splitChild? row21932Orientation.signs box21932_1_gram24_run0 0 0 1 2 (61636226976986) true = box21932_1_gram24_right := by decide +kernel

private def box21932_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram24_left.bind (run row21932Orientation.signs 32 0x40a9a096a086a9b5a065a58486748493985380539543904360728532843282714351654154315421532143217021946021503210a58671642153a04390438672607261428532813282714351325140516541543154215321432170215021))).map Grid.toRows)
private def box21932_1_gram25_run0 : Option (Grid 12) := box21932_1_gram25_run0Rows.map Grid.ofRows
private theorem box21932_1_gram25_run0_eq : (box21932_1_gram24_left.bind (run row21932Orientation.signs 32 0x40a9a096a086a9b5a065a58486748493985380539543904360728532843282714351654154315421532143217021946021503210a58671642153a04390438672607261428532813282714351325140516541543154215321432170215021)) = box21932_1_gram25_run0 := by decide +kernel

private def box21932_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram25_run0.bind (run row21932Orientation.signs 15 0x40a9a096a086a9b5a065a584867484939853805395439043607285328432))).map Grid.toRows)
private def box21932_1_gram25_run32 : Option (Grid 12) := box21932_1_gram25_run32Rows.map Grid.ofRows
private theorem box21932_1_gram25_run32_eq : (box21932_1_gram25_run0.bind (run row21932Orientation.signs 15 0x40a9a096a086a9b5a065a584867484939853805395439043607285328432)) = box21932_1_gram25_run32 := by decide +kernel

private theorem box21932_1_gram25_run : box21932_1_gram24_left.bind (run row21932Orientation.signs 47 0x40a9a096a086a9b5a065a58486748493985380539543904360728532843282714351654154315421532143217021946021503210a58671642153a04390438672607261428532813282714351325140516541543154215321432170215021) = box21932_1_gram25_run32 :=
  run_from_eq row21932Orientation.signs 32 15 0x40a9a096a086a9b5a065a58486748493985380539543904360728532843282714351654154315421532143217021946021503210a58671642153a04390438672607261428532813282714351325140516541543154215321432170215021 box21932_1_gram25_run0_eq (box21932_1_gram25_run32_eq)

def box21932_1_gram25 : Tree 12 := .close 47 0x40a9a096a086a9b5a065a58486748493985380539543904360728532843282714351654154315421532143217021946021503210a58671642153a04390438672607261428532813282714351325140516541543154215321432170215021
private theorem box21932_1_gram25_checked : box21932_1_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram25_run (by decide +kernel)

private def box21932_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram24_right.bind (run row21932Orientation.signs 19 0x8132827181328271946090438132827165419460716490436142405154215321432150213210))).map Grid.toRows)
private def box21932_1_gram26_run0 : Option (Grid 12) := box21932_1_gram26_run0Rows.map Grid.ofRows
private theorem box21932_1_gram26_run0_eq : (box21932_1_gram24_right.bind (run row21932Orientation.signs 19 0x8132827181328271946090438132827165419460716490436142405154215321432150213210)) = box21932_1_gram26_run0 := by decide +kernel

private theorem box21932_1_gram26_run : box21932_1_gram24_right.bind (run row21932Orientation.signs 19 0x8132827181328271946090438132827165419460716490436142405154215321432150213210) = box21932_1_gram26_run0 :=
  box21932_1_gram26_run0_eq

private def box21932_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram26_run0 0 0 2 4 (-70949320021424) false).map Grid.toRows)
private def box21932_1_gram26_left : Option (Grid 12) := box21932_1_gram26_leftRows.map Grid.ofRows
private theorem box21932_1_gram26_left_eq : splitChild? row21932Orientation.signs box21932_1_gram26_run0 0 0 2 4 (-70949320021424) false = box21932_1_gram26_left := by decide +kernel

private def box21932_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram26_run0 0 0 2 4 (-70949320021424) true).map Grid.toRows)
private def box21932_1_gram26_right : Option (Grid 12) := box21932_1_gram26_rightRows.map Grid.ofRows
private theorem box21932_1_gram26_right_eq : splitChild? row21932Orientation.signs box21932_1_gram26_run0 0 0 2 4 (-70949320021424) true = box21932_1_gram26_right := by decide +kernel

private def box21932_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram26_left.bind (run row21932Orientation.signs 32 0x54a35493a3828271a25195baa5b9a586a186a9b5a284867495438532843281328671827165419460a9409510a586a0868674a2747164a15491439043607276426142704285328432543282714051542143218021))).map Grid.toRows)
private def box21932_1_gram27_run0 : Option (Grid 12) := box21932_1_gram27_run0Rows.map Grid.ofRows
private theorem box21932_1_gram27_run0_eq : (box21932_1_gram26_left.bind (run row21932Orientation.signs 32 0x54a35493a3828271a25195baa5b9a586a186a9b5a284867495438532843281328671827165419460a9409510a586a0868674a2747164a15491439043607276426142704285328432543282714051542143218021)) = box21932_1_gram27_run0 := by decide +kernel

private def box21932_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram27_run0.bind (run row21932Orientation.signs 10 0x54a35493a3828271a25195baa5b9a586a186a9b5))).map Grid.toRows)
private def box21932_1_gram27_run32 : Option (Grid 12) := box21932_1_gram27_run32Rows.map Grid.ofRows
private theorem box21932_1_gram27_run32_eq : (box21932_1_gram27_run0.bind (run row21932Orientation.signs 10 0x54a35493a3828271a25195baa5b9a586a186a9b5)) = box21932_1_gram27_run32 := by decide +kernel

private theorem box21932_1_gram27_run : box21932_1_gram26_left.bind (run row21932Orientation.signs 42 0x54a35493a3828271a25195baa5b9a586a186a9b5a284867495438532843281328671827165419460a9409510a586a0868674a2747164a15491439043607276426142704285328432543282714051542143218021) = box21932_1_gram27_run32 :=
  run_from_eq row21932Orientation.signs 32 10 0x54a35493a3828271a25195baa5b9a586a186a9b5a284867495438532843281328671827165419460a9409510a586a0868674a2747164a15491439043607276426142704285328432543282714051542143218021 box21932_1_gram27_run0_eq (box21932_1_gram27_run32_eq)

def box21932_1_gram27 : Tree 12 := .close 42 0x54a35493a3828271a25195baa5b9a586a186a9b5a284867495438532843281328671827165419460a9409510a586a0868674a2747164a15491439043607276426142704285328432543282714051542143218021
private theorem box21932_1_gram27_checked : box21932_1_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram27_run (by decide +kernel)

private def box21932_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram26_right.bind (run row21932Orientation.signs 32 0xa382a3528271a251a5b9a586a186a9b5a28486748493954385328432813298718271954165419460a940a586a0868674a2647164a154914390436072976276426142704285328432543281328271405165415421432180219240))).map Grid.toRows)
private def box21932_1_gram28_run0 : Option (Grid 12) := box21932_1_gram28_run0Rows.map Grid.ofRows
private theorem box21932_1_gram28_run0_eq : (box21932_1_gram26_right.bind (run row21932Orientation.signs 32 0xa382a3528271a251a5b9a586a186a9b5a28486748493954385328432813298718271954165419460a940a586a0868674a2647164a154914390436072976276426142704285328432543281328271405165415421432180219240)) = box21932_1_gram28_run0 := by decide +kernel

private def box21932_1_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram28_run0.bind (run row21932Orientation.signs 13 0xa382a3528271a251a5b9a586a186a9b5a2848674849395438532))).map Grid.toRows)
private def box21932_1_gram28_run32 : Option (Grid 12) := box21932_1_gram28_run32Rows.map Grid.ofRows
private theorem box21932_1_gram28_run32_eq : (box21932_1_gram28_run0.bind (run row21932Orientation.signs 13 0xa382a3528271a251a5b9a586a186a9b5a2848674849395438532)) = box21932_1_gram28_run32 := by decide +kernel

private theorem box21932_1_gram28_run : box21932_1_gram26_right.bind (run row21932Orientation.signs 45 0xa382a3528271a251a5b9a586a186a9b5a28486748493954385328432813298718271954165419460a940a586a0868674a2647164a154914390436072976276426142704285328432543281328271405165415421432180219240) = box21932_1_gram28_run32 :=
  run_from_eq row21932Orientation.signs 32 13 0xa382a3528271a251a5b9a586a186a9b5a28486748493954385328432813298718271954165419460a940a586a0868674a2647164a154914390436072976276426142704285328432543281328271405165415421432180219240 box21932_1_gram28_run0_eq (box21932_1_gram28_run32_eq)

def box21932_1_gram28 : Tree 12 := .close 45 0xa382a3528271a251a5b9a586a186a9b5a28486748493954385328432813298718271954165419460a940a586a0868674a2647164a154914390436072976276426142704285328432543281328271405165415421432180219240
private theorem box21932_1_gram28_checked : box21932_1_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box21932_1_gram28_run (by decide +kernel)

def box21932_1_gram26 : Tree 12 := .split 19 0x8132827181328271946090438132827165419460716490436142405154215321432150213210 2 4 (-70949320021424) box21932_1_gram27 box21932_1_gram28
private theorem box21932_1_gram26_checked : box21932_1_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box21932_1_gram26_run box21932_1_gram26_left_eq box21932_1_gram26_right_eq box21932_1_gram27_checked box21932_1_gram28_checked

def box21932_1_gram24 : Tree 12 := .split 12 0x946071649043614243514051617260727642704254324321 1 2 (61636226976986) box21932_1_gram25 box21932_1_gram26
private theorem box21932_1_gram24_checked : box21932_1_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box21932_1_gram24_run box21932_1_gram24_left_eq box21932_1_gram24_right_eq box21932_1_gram25_checked box21932_1_gram26_checked

def box21932_1_gram18 : Tree 12 := .split 12 0x215353213210215353213210215343818421532150213210 2 4 (-82203037179780) box21932_1_gram19 box21932_1_gram24
private theorem box21932_1_gram18_checked : box21932_1_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box21932_1_gram18_run box21932_1_gram18_left_eq box21932_1_gram18_right_eq box21932_1_gram19_checked box21932_1_gram24_checked

private def box21932_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram17_right.bind (run row21932Orientation.signs 14 0x21303210753254327321432150212130321043722130321021303210))).map Grid.toRows)
private def box21932_1_gram29_run0 : Option (Grid 12) := box21932_1_gram29_run0Rows.map Grid.ofRows
private theorem box21932_1_gram29_run0_eq : (box21932_1_gram17_right.bind (run row21932Orientation.signs 14 0x21303210753254327321432150212130321043722130321021303210)) = box21932_1_gram29_run0 := by decide +kernel

private theorem box21932_1_gram29_run : box21932_1_gram17_right.bind (run row21932Orientation.signs 14 0x21303210753254327321432150212130321043722130321021303210) = box21932_1_gram29_run0 :=
  box21932_1_gram29_run0_eq

private def box21932_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram29_run0 0 0 2 4 (-82203037179780) false).map Grid.toRows)
private def box21932_1_gram29_left : Option (Grid 12) := box21932_1_gram29_leftRows.map Grid.ofRows
private theorem box21932_1_gram29_left_eq : splitChild? row21932Orientation.signs box21932_1_gram29_run0 0 0 2 4 (-82203037179780) false = box21932_1_gram29_left := by decide +kernel

private def box21932_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram29_run0 0 0 2 4 (-82203037179780) true).map Grid.toRows)
private def box21932_1_gram29_right : Option (Grid 12) := box21932_1_gram29_rightRows.map Grid.ofRows
private theorem box21932_1_gram29_right_eq : splitChild? row21932Orientation.signs box21932_1_gram29_run0 0 0 2 4 (-82203037179780) true = box21932_1_gram29_right := by decide +kernel

private theorem box21932_1_gram30_run : box21932_1_gram29_left.bind (run row21932Orientation.signs 0 0x0) = box21932_1_gram29_left :=
  run_from_zero row21932Orientation.signs 0 box21932_1_gram29_left

private def box21932_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram29_left 0 0 2 4 (-93456754338137) false).map Grid.toRows)
private def box21932_1_gram30_left : Option (Grid 12) := box21932_1_gram30_leftRows.map Grid.ofRows
private theorem box21932_1_gram30_left_eq : splitChild? row21932Orientation.signs box21932_1_gram29_left 0 0 2 4 (-93456754338137) false = box21932_1_gram30_left := by decide +kernel

private def box21932_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram29_left 0 0 2 4 (-93456754338137) true).map Grid.toRows)
private def box21932_1_gram30_right : Option (Grid 12) := box21932_1_gram30_rightRows.map Grid.ofRows
private theorem box21932_1_gram30_right_eq : splitChild? row21932Orientation.signs box21932_1_gram29_left 0 0 2 4 (-93456754338137) true = box21932_1_gram30_right := by decide +kernel

private def box21932_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram30_left.bind (run row21932Orientation.signs 26 0xa0868032867182718132827171646190976094609160a674a27497649163a74386726372617260727642a3427142704240314321))).map Grid.toRows)
private def box21932_1_gram31_run0 : Option (Grid 12) := box21932_1_gram31_run0Rows.map Grid.ofRows
private theorem box21932_1_gram31_run0_eq : (box21932_1_gram30_left.bind (run row21932Orientation.signs 26 0xa0868032867182718132827171646190976094609160a674a27497649163a74386726372617260727642a3427142704240314321)) = box21932_1_gram31_run0 := by decide +kernel

private theorem box21932_1_gram31_run : box21932_1_gram30_left.bind (run row21932Orientation.signs 26 0xa0868032867182718132827171646190976094609160a674a27497649163a74386726372617260727642a3427142704240314321) = box21932_1_gram31_run0 :=
  box21932_1_gram31_run0_eq

private def box21932_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram31_run0 0 0 1 2 (87725499357933) false).map Grid.toRows)
private def box21932_1_gram31_left : Option (Grid 12) := box21932_1_gram31_leftRows.map Grid.ofRows
private theorem box21932_1_gram31_left_eq : splitChild? row21932Orientation.signs box21932_1_gram31_run0 0 0 1 2 (87725499357933) false = box21932_1_gram31_left := by decide +kernel

private def box21932_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram31_run0 0 0 1 2 (87725499357933) true).map Grid.toRows)
private def box21932_1_gram31_right : Option (Grid 12) := box21932_1_gram31_rightRows.map Grid.ofRows
private theorem box21932_1_gram31_right_eq : splitChild? row21932Orientation.signs box21932_1_gram31_run0 0 0 1 2 (87725499357933) true = box21932_1_gram31_right := by decide +kernel

private def box21932_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram31_left.bind (run row21932Orientation.signs 32 0xa9b5a974a7549573a753a5329781987197617321946095baa5b9a9b5a574a27471649573a743a24391436172a342734271426142a53275328132978198719571a24140315421732153214321a9603210))).map Grid.toRows)
private def box21932_1_gram32_run0 : Option (Grid 12) := box21932_1_gram32_run0Rows.map Grid.ofRows
private theorem box21932_1_gram32_run0_eq : (box21932_1_gram31_left.bind (run row21932Orientation.signs 32 0xa9b5a974a7549573a753a5329781987197617321946095baa5b9a9b5a574a27471649573a743a24391436172a342734271426142a53275328132978198719571a24140315421732153214321a9603210)) = box21932_1_gram32_run0 := by decide +kernel

private def box21932_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram32_run0.bind (run row21932Orientation.signs 8 0xa9b5a974a7549573a753a53297819871))).map Grid.toRows)
private def box21932_1_gram32_run32 : Option (Grid 12) := box21932_1_gram32_run32Rows.map Grid.ofRows
private theorem box21932_1_gram32_run32_eq : (box21932_1_gram32_run0.bind (run row21932Orientation.signs 8 0xa9b5a974a7549573a753a53297819871)) = box21932_1_gram32_run32 := by decide +kernel

private theorem box21932_1_gram32_run : box21932_1_gram31_left.bind (run row21932Orientation.signs 40 0xa9b5a974a7549573a753a5329781987197617321946095baa5b9a9b5a574a27471649573a743a24391436172a342734271426142a53275328132978198719571a24140315421732153214321a9603210) = box21932_1_gram32_run32 :=
  run_from_eq row21932Orientation.signs 32 8 0xa9b5a974a7549573a753a5329781987197617321946095baa5b9a9b5a574a27471649573a743a24391436172a342734271426142a53275328132978198719571a24140315421732153214321a9603210 box21932_1_gram32_run0_eq (box21932_1_gram32_run32_eq)

def box21932_1_gram32 : Tree 12 := .close 40 0xa9b5a974a7549573a753a5329781987197617321946095baa5b9a9b5a574a27471649573a743a24391436172a342734271426142a53275328132978198719571a24140315421732153214321a9603210
private theorem box21932_1_gram32_checked : box21932_1_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram32_run (by decide +kernel)

private def box21932_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram31_right.bind (run row21932Orientation.signs 19 0x63a9a396a9b5a674a5749573a75363729762a34275325421732153214321a960213092103210))).map Grid.toRows)
private def box21932_1_gram33_run0 : Option (Grid 12) := box21932_1_gram33_run0Rows.map Grid.ofRows
private theorem box21932_1_gram33_run0_eq : (box21932_1_gram31_right.bind (run row21932Orientation.signs 19 0x63a9a396a9b5a674a5749573a75363729762a34275325421732153214321a960213092103210)) = box21932_1_gram33_run0 := by decide +kernel

private theorem box21932_1_gram33_run : box21932_1_gram31_right.bind (run row21932Orientation.signs 19 0x63a9a396a9b5a674a5749573a75363729762a34275325421732153214321a960213092103210) = box21932_1_gram33_run0 :=
  box21932_1_gram33_run0_eq

def box21932_1_gram33 : Tree 12 := .close 19 0x63a9a396a9b5a674a5749573a75363729762a34275325421732153214321a960213092103210
private theorem box21932_1_gram33_checked : box21932_1_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram31_right = true :=
  Tree.checkToFrom_close_eq box21932_1_gram33_run (by decide +kernel)

def box21932_1_gram31 : Tree 12 := .split 26 0xa0868032867182718132827171646190976094609160a674a27497649163a74386726372617260727642a3427142704240314321 1 2 (87725499357933) box21932_1_gram32 box21932_1_gram33
private theorem box21932_1_gram31_checked : box21932_1_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram30_left = true :=
  Tree.checkToFrom_split_eq box21932_1_gram31_run box21932_1_gram31_left_eq box21932_1_gram31_right_eq box21932_1_gram32_checked box21932_1_gram33_checked

private def box21932_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram30_right.bind (run row21932Orientation.signs 32 0xa940a286a086867195718271802197628132827186939283813298718271924071649143a342614297609460a274a74363726172607297627642734270424051542143219240))).map Grid.toRows)
private def box21932_1_gram34_run0 : Option (Grid 12) := box21932_1_gram34_run0Rows.map Grid.ofRows
private theorem box21932_1_gram34_run0_eq : (box21932_1_gram30_right.bind (run row21932Orientation.signs 32 0xa940a286a086867195718271802197628132827186939283813298718271924071649143a342614297609460a274a74363726172607297627642734270424051542143219240)) = box21932_1_gram34_run0 := by decide +kernel

private def box21932_1_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram34_run0.bind (run row21932Orientation.signs 3 0xa940a286a086))).map Grid.toRows)
private def box21932_1_gram34_run32 : Option (Grid 12) := box21932_1_gram34_run32Rows.map Grid.ofRows
private theorem box21932_1_gram34_run32_eq : (box21932_1_gram34_run0.bind (run row21932Orientation.signs 3 0xa940a286a086)) = box21932_1_gram34_run32 := by decide +kernel

private theorem box21932_1_gram34_run : box21932_1_gram30_right.bind (run row21932Orientation.signs 35 0xa940a286a086867195718271802197628132827186939283813298718271924071649143a342614297609460a274a74363726172607297627642734270424051542143219240) = box21932_1_gram34_run32 :=
  run_from_eq row21932Orientation.signs 32 3 0xa940a286a086867195718271802197628132827186939283813298718271924071649143a342614297609460a274a74363726172607297627642734270424051542143219240 box21932_1_gram34_run0_eq (box21932_1_gram34_run32_eq)

private def box21932_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram34_run32 0 0 1 2 (87725499357933) false).map Grid.toRows)
private def box21932_1_gram34_left : Option (Grid 12) := box21932_1_gram34_leftRows.map Grid.ofRows
private theorem box21932_1_gram34_left_eq : splitChild? row21932Orientation.signs box21932_1_gram34_run32 0 0 1 2 (87725499357933) false = box21932_1_gram34_left := by decide +kernel

private def box21932_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram34_run32 0 0 1 2 (87725499357933) true).map Grid.toRows)
private def box21932_1_gram34_right : Option (Grid 12) := box21932_1_gram34_rightRows.map Grid.ofRows
private theorem box21932_1_gram34_right_eq : splitChild? row21932Orientation.signs box21932_1_gram34_run32 0 0 1 2 (87725499357933) true = box21932_1_gram34_right := by decide +kernel

private def box21932_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram34_left.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a674a574a054a7539543a3429460a94095baa5b9a587a086a9b5a2748693a743954390436372607273427042a53285327532803282714051542173215321432150213210))).map Grid.toRows)
private def box21932_1_gram35_run0 : Option (Grid 12) := box21932_1_gram35_run0Rows.map Grid.ofRows
private theorem box21932_1_gram35_run0_eq : (box21932_1_gram34_left.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a674a574a054a7539543a3429460a94095baa5b9a587a086a9b5a2748693a743954390436372607273427042a53285327532803282714051542173215321432150213210)) = box21932_1_gram35_run0 := by decide +kernel

private def box21932_1_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram35_run0.bind (run row21932Orientation.signs 6 0x40a990a6a096a9b5a674a574))).map Grid.toRows)
private def box21932_1_gram35_run32 : Option (Grid 12) := box21932_1_gram35_run32Rows.map Grid.ofRows
private theorem box21932_1_gram35_run32_eq : (box21932_1_gram35_run0.bind (run row21932Orientation.signs 6 0x40a990a6a096a9b5a674a574)) = box21932_1_gram35_run32 := by decide +kernel

private theorem box21932_1_gram35_run : box21932_1_gram34_left.bind (run row21932Orientation.signs 38 0x40a990a6a096a9b5a674a574a054a7539543a3429460a94095baa5b9a587a086a9b5a2748693a743954390436372607273427042a53285327532803282714051542173215321432150213210) = box21932_1_gram35_run32 :=
  run_from_eq row21932Orientation.signs 32 6 0x40a990a6a096a9b5a674a574a054a7539543a3429460a94095baa5b9a587a086a9b5a2748693a743954390436372607273427042a53285327532803282714051542173215321432150213210 box21932_1_gram35_run0_eq (box21932_1_gram35_run32_eq)

def box21932_1_gram35 : Tree 12 := .close 38 0x40a990a6a096a9b5a674a574a054a7539543a3429460a94095baa5b9a587a086a9b5a2748693a743954390436372607273427042a53285327532803282714051542173215321432150213210
private theorem box21932_1_gram35_checked : box21932_1_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram35_run (by decide +kernel)

private def box21932_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram34_right.bind (run row21932Orientation.signs 27 0x9460945095baa5b9a587a9b5a574a5739573a7536072a342734285327532703295718271405175215421732153214321502121303210))).map Grid.toRows)
private def box21932_1_gram36_run0 : Option (Grid 12) := box21932_1_gram36_run0Rows.map Grid.ofRows
private theorem box21932_1_gram36_run0_eq : (box21932_1_gram34_right.bind (run row21932Orientation.signs 27 0x9460945095baa5b9a587a9b5a574a5739573a7536072a342734285327532703295718271405175215421732153214321502121303210)) = box21932_1_gram36_run0 := by decide +kernel

private theorem box21932_1_gram36_run : box21932_1_gram34_right.bind (run row21932Orientation.signs 27 0x9460945095baa5b9a587a9b5a574a5739573a7536072a342734285327532703295718271405175215421732153214321502121303210) = box21932_1_gram36_run0 :=
  box21932_1_gram36_run0_eq

def box21932_1_gram36 : Tree 12 := .close 27 0x9460945095baa5b9a587a9b5a574a5739573a7536072a342734285327532703295718271405175215421732153214321502121303210
private theorem box21932_1_gram36_checked : box21932_1_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box21932_1_gram36_run (by decide +kernel)

def box21932_1_gram34 : Tree 12 := .split 35 0xa940a286a086867195718271802197628132827186939283813298718271924071649143a342614297609460a274a74363726172607297627642734270424051542143219240 1 2 (87725499357933) box21932_1_gram35 box21932_1_gram36
private theorem box21932_1_gram34_checked : box21932_1_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box21932_1_gram34_run box21932_1_gram34_left_eq box21932_1_gram34_right_eq box21932_1_gram35_checked box21932_1_gram36_checked

def box21932_1_gram30 : Tree 12 := .split 0 0x0 2 4 (-93456754338137) box21932_1_gram31 box21932_1_gram34
private theorem box21932_1_gram30_checked : box21932_1_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box21932_1_gram30_run box21932_1_gram30_left_eq box21932_1_gram30_right_eq box21932_1_gram31_checked box21932_1_gram34_checked

private def box21932_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram29_right.bind (run row21932Orientation.signs 2 0x61727642))).map Grid.toRows)
private def box21932_1_gram37_run0 : Option (Grid 12) := box21932_1_gram37_run0Rows.map Grid.ofRows
private theorem box21932_1_gram37_run0_eq : (box21932_1_gram29_right.bind (run row21932Orientation.signs 2 0x61727642)) = box21932_1_gram37_run0 := by decide +kernel

private theorem box21932_1_gram37_run : box21932_1_gram29_right.bind (run row21932Orientation.signs 2 0x61727642) = box21932_1_gram37_run0 :=
  box21932_1_gram37_run0_eq

private def box21932_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram37_run0 0 0 2 4 (-70949320021424) false).map Grid.toRows)
private def box21932_1_gram37_left : Option (Grid 12) := box21932_1_gram37_leftRows.map Grid.ofRows
private theorem box21932_1_gram37_left_eq : splitChild? row21932Orientation.signs box21932_1_gram37_run0 0 0 2 4 (-70949320021424) false = box21932_1_gram37_left := by decide +kernel

private def box21932_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram37_run0 0 0 2 4 (-70949320021424) true).map Grid.toRows)
private def box21932_1_gram37_right : Option (Grid 12) := box21932_1_gram37_rightRows.map Grid.ofRows
private theorem box21932_1_gram37_right_eq : splitChild? row21932Orientation.signs box21932_1_gram37_run0 0 0 2 4 (-70949320021424) true = box21932_1_gram37_right := by decide +kernel

private def box21932_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram37_left.bind (run row21932Orientation.signs 16 0xa940a0868032867182719460a2747164a7438672607276426142704240515421))).map Grid.toRows)
private def box21932_1_gram38_run0 : Option (Grid 12) := box21932_1_gram38_run0Rows.map Grid.ofRows
private theorem box21932_1_gram38_run0_eq : (box21932_1_gram37_left.bind (run row21932Orientation.signs 16 0xa940a0868032867182719460a2747164a7438672607276426142704240515421)) = box21932_1_gram38_run0 := by decide +kernel

private theorem box21932_1_gram38_run : box21932_1_gram37_left.bind (run row21932Orientation.signs 16 0xa940a0868032867182719460a2747164a7438672607276426142704240515421) = box21932_1_gram38_run0 :=
  box21932_1_gram38_run0_eq

private def box21932_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram38_run0 0 0 1 2 (87725499357933) false).map Grid.toRows)
private def box21932_1_gram38_left : Option (Grid 12) := box21932_1_gram38_leftRows.map Grid.ofRows
private theorem box21932_1_gram38_left_eq : splitChild? row21932Orientation.signs box21932_1_gram38_run0 0 0 1 2 (87725499357933) false = box21932_1_gram38_left := by decide +kernel

private def box21932_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram38_run0 0 0 1 2 (87725499357933) true).map Grid.toRows)
private def box21932_1_gram38_right : Option (Grid 12) := box21932_1_gram38_rightRows.map Grid.ofRows
private theorem box21932_1_gram38_right_eq : splitChild? row21932Orientation.signs box21932_1_gram38_run0 0 0 1 2 (87725499357933) true = box21932_1_gram38_right := by decide +kernel

private def box21932_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram38_left.bind (run row21932Orientation.signs 29 0x95baa5b9a586a9b586749543853284328671827195419460a940a586a08686749043654271428532843280328271405154215321432150213210))).map Grid.toRows)
private def box21932_1_gram39_run0 : Option (Grid 12) := box21932_1_gram39_run0Rows.map Grid.ofRows
private theorem box21932_1_gram39_run0_eq : (box21932_1_gram38_left.bind (run row21932Orientation.signs 29 0x95baa5b9a586a9b586749543853284328671827195419460a940a586a08686749043654271428532843280328271405154215321432150213210)) = box21932_1_gram39_run0 := by decide +kernel

private theorem box21932_1_gram39_run : box21932_1_gram38_left.bind (run row21932Orientation.signs 29 0x95baa5b9a586a9b586749543853284328671827195419460a940a586a08686749043654271428532843280328271405154215321432150213210) = box21932_1_gram39_run0 :=
  box21932_1_gram39_run0_eq

def box21932_1_gram39 : Tree 12 := .close 29 0x95baa5b9a586a9b586749543853284328671827195419460a940a586a08686749043654271428532843280328271405154215321432150213210
private theorem box21932_1_gram39_checked : box21932_1_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram39_run (by decide +kernel)

private def box21932_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram38_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a7539543946095baa5b9a587a086a9b5a5738073a74395439043a34273426042853275328271405195415421732153214321502121303210))).map Grid.toRows)
private def box21932_1_gram40_run0 : Option (Grid 12) := box21932_1_gram40_run0Rows.map Grid.ofRows
private theorem box21932_1_gram40_run0_eq : (box21932_1_gram38_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a7539543946095baa5b9a587a086a9b5a5738073a74395439043a34273426042853275328271405195415421732153214321502121303210)) = box21932_1_gram40_run0 := by decide +kernel

private theorem box21932_1_gram40_run : box21932_1_gram38_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a7539543946095baa5b9a587a086a9b5a5738073a74395439043a34273426042853275328271405195415421732153214321502121303210) = box21932_1_gram40_run0 :=
  box21932_1_gram40_run0_eq

def box21932_1_gram40 : Tree 12 := .close 32 0xa096a9b5a674a054a7539543946095baa5b9a587a086a9b5a5738073a74395439043a34273426042853275328271405195415421732153214321502121303210
private theorem box21932_1_gram40_checked : box21932_1_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box21932_1_gram40_run (by decide +kernel)

def box21932_1_gram38 : Tree 12 := .split 16 0xa940a0868032867182719460a2747164a7438672607276426142704240515421 1 2 (87725499357933) box21932_1_gram39 box21932_1_gram40
private theorem box21932_1_gram38_checked : box21932_1_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box21932_1_gram38_run box21932_1_gram38_left_eq box21932_1_gram38_right_eq box21932_1_gram39_checked box21932_1_gram40_checked

private def box21932_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram37_right.bind (run row21932Orientation.signs 27 0xa940a586a086802194609043867185718271405154328132537182719460a26471648672607276426542734261427042405154214321))).map Grid.toRows)
private def box21932_1_gram41_run0 : Option (Grid 12) := box21932_1_gram41_run0Rows.map Grid.ofRows
private theorem box21932_1_gram41_run0_eq : (box21932_1_gram37_right.bind (run row21932Orientation.signs 27 0xa940a586a086802194609043867185718271405154328132537182719460a26471648672607276426542734261427042405154214321)) = box21932_1_gram41_run0 := by decide +kernel

private theorem box21932_1_gram41_run : box21932_1_gram37_right.bind (run row21932Orientation.signs 27 0xa940a586a086802194609043867185718271405154328132537182719460a26471648672607276426542734261427042405154214321) = box21932_1_gram41_run0 :=
  box21932_1_gram41_run0_eq

private def box21932_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram41_run0 0 0 1 2 (87725499357933) false).map Grid.toRows)
private def box21932_1_gram41_left : Option (Grid 12) := box21932_1_gram41_leftRows.map Grid.ofRows
private theorem box21932_1_gram41_left_eq : splitChild? row21932Orientation.signs box21932_1_gram41_run0 0 0 1 2 (87725499357933) false = box21932_1_gram41_left := by decide +kernel

private def box21932_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram41_run0 0 0 1 2 (87725499357933) true).map Grid.toRows)
private def box21932_1_gram41_right : Option (Grid 12) := box21932_1_gram41_rightRows.map Grid.ofRows
private theorem box21932_1_gram41_right_eq : splitChild? row21932Orientation.signs box21932_1_gram41_run0 0 0 1 2 (87725499357933) true = box21932_1_gram41_right := by decide +kernel

private def box21932_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram41_left.bind (run row21932Orientation.signs 32 0xa54343a2a382a3428271a25154909460a24095baa5b9a586a186a086a9b5a58486747164a1549543904361428532843282714051654154215321432150213210))).map Grid.toRows)
private def box21932_1_gram42_run0 : Option (Grid 12) := box21932_1_gram42_run0Rows.map Grid.ofRows
private theorem box21932_1_gram42_run0_eq : (box21932_1_gram41_left.bind (run row21932Orientation.signs 32 0xa54343a2a382a3428271a25154909460a24095baa5b9a586a186a086a9b5a58486747164a1549543904361428532843282714051654154215321432150213210)) = box21932_1_gram42_run0 := by decide +kernel

private theorem box21932_1_gram42_run : box21932_1_gram41_left.bind (run row21932Orientation.signs 32 0xa54343a2a382a3428271a25154909460a24095baa5b9a586a186a086a9b5a58486747164a1549543904361428532843282714051654154215321432150213210) = box21932_1_gram42_run0 :=
  box21932_1_gram42_run0_eq

def box21932_1_gram42 : Tree 12 := .close 32 0xa54343a2a382a3428271a25154909460a24095baa5b9a586a186a086a9b5a58486747164a1549543904361428532843282714051654154215321432150213210
private theorem box21932_1_gram42_checked : box21932_1_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram42_run (by decide +kernel)

private def box21932_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram41_right.bind (run row21932Orientation.signs 23 0x65a0659095baa5b9a586a086a9b5a065a58486749543904385328432827195416541542153214321502121303210))).map Grid.toRows)
private def box21932_1_gram43_run0 : Option (Grid 12) := box21932_1_gram43_run0Rows.map Grid.ofRows
private theorem box21932_1_gram43_run0_eq : (box21932_1_gram41_right.bind (run row21932Orientation.signs 23 0x65a0659095baa5b9a586a086a9b5a065a58486749543904385328432827195416541542153214321502121303210)) = box21932_1_gram43_run0 := by decide +kernel

private theorem box21932_1_gram43_run : box21932_1_gram41_right.bind (run row21932Orientation.signs 23 0x65a0659095baa5b9a586a086a9b5a065a58486749543904385328432827195416541542153214321502121303210) = box21932_1_gram43_run0 :=
  box21932_1_gram43_run0_eq

def box21932_1_gram43 : Tree 12 := .close 23 0x65a0659095baa5b9a586a086a9b5a065a58486749543904385328432827195416541542153214321502121303210
private theorem box21932_1_gram43_checked : box21932_1_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box21932_1_gram43_run (by decide +kernel)

def box21932_1_gram41 : Tree 12 := .split 27 0xa940a586a086802194609043867185718271405154328132537182719460a26471648672607276426542734261427042405154214321 1 2 (87725499357933) box21932_1_gram42 box21932_1_gram43
private theorem box21932_1_gram41_checked : box21932_1_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram37_right = true :=
  Tree.checkToFrom_split_eq box21932_1_gram41_run box21932_1_gram41_left_eq box21932_1_gram41_right_eq box21932_1_gram42_checked box21932_1_gram43_checked

def box21932_1_gram37 : Tree 12 := .split 2 0x61727642 2 4 (-70949320021424) box21932_1_gram38 box21932_1_gram41
private theorem box21932_1_gram37_checked : box21932_1_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box21932_1_gram37_run box21932_1_gram37_left_eq box21932_1_gram37_right_eq box21932_1_gram38_checked box21932_1_gram41_checked

def box21932_1_gram29 : Tree 12 := .split 14 0x21303210753254327321432150212130321043722130321021303210 2 4 (-82203037179780) box21932_1_gram30 box21932_1_gram37
private theorem box21932_1_gram29_checked : box21932_1_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_1_gram29_run box21932_1_gram29_left_eq box21932_1_gram29_right_eq box21932_1_gram30_checked box21932_1_gram37_checked

def box21932_1_gram17 : Tree 12 := .split 2 0x70647642 1 2 (77388515825662) box21932_1_gram18 box21932_1_gram29
private theorem box21932_1_gram17_checked : box21932_1_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_1_gram17_run box21932_1_gram17_left_eq box21932_1_gram17_right_eq box21932_1_gram18_checked box21932_1_gram29_checked

private def box21932_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram16_right.bind (run row21932Orientation.signs 3 0x764242767642))).map Grid.toRows)
private def box21932_1_gram44_run0 : Option (Grid 12) := box21932_1_gram44_run0Rows.map Grid.ofRows
private theorem box21932_1_gram44_run0_eq : (box21932_1_gram16_right.bind (run row21932Orientation.signs 3 0x764242767642)) = box21932_1_gram44_run0 := by decide +kernel

private theorem box21932_1_gram44_run : box21932_1_gram16_right.bind (run row21932Orientation.signs 3 0x764242767642) = box21932_1_gram44_run0 :=
  box21932_1_gram44_run0_eq

def box21932_1_gram44 : Tree 12 := .close 3 0x764242767642
private theorem box21932_1_gram44_checked : box21932_1_gram44.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box21932_1_gram44_run (by decide +kernel)

def box21932_1_gram16 : Tree 12 := .split 10 0x8271213032102153213032102153213032102153 2 4 (-59695602863067) box21932_1_gram17 box21932_1_gram44
theorem box21932_1_gram16_checked : box21932_1_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box21932_1_gram16_run box21932_1_gram16_left_eq box21932_1_gram16_right_eq box21932_1_gram17_checked box21932_1_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
