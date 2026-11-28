module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box02.Bounds

/-! # Gram checks for row 21932 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram17_right.bind (run row21932Orientation.signs 19 0x7532543280327032827173214321502121303210213032104372213032102130321021303210))).map Grid.toRows)
private def box21932_2_gram29_run0 : Option (Grid 12) := box21932_2_gram29_run0Rows.map Grid.ofRows
private theorem box21932_2_gram29_run0_eq : (box21932_2_gram17_right.bind (run row21932Orientation.signs 19 0x7532543280327032827173214321502121303210213032104372213032102130321021303210)) = box21932_2_gram29_run0 := by decide +kernel

private theorem box21932_2_gram29_run : box21932_2_gram17_right.bind (run row21932Orientation.signs 19 0x7532543280327032827173214321502121303210213032104372213032102130321021303210) = box21932_2_gram29_run0 :=
  box21932_2_gram29_run0_eq

private def box21932_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram29_run0 0 0 2 4 (-82748522953620) false).map Grid.toRows)
private def box21932_2_gram29_left : Option (Grid 12) := box21932_2_gram29_leftRows.map Grid.ofRows
private theorem box21932_2_gram29_left_eq : splitChild? row21932Orientation.signs box21932_2_gram29_run0 0 0 2 4 (-82748522953620) false = box21932_2_gram29_left := by decide +kernel

private def box21932_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram29_run0 0 0 2 4 (-82748522953620) true).map Grid.toRows)
private def box21932_2_gram29_right : Option (Grid 12) := box21932_2_gram29_rightRows.map Grid.ofRows
private theorem box21932_2_gram29_right_eq : splitChild? row21932Orientation.signs box21932_2_gram29_run0 0 0 2 4 (-82748522953620) true = box21932_2_gram29_right := by decide +kernel

private theorem box21932_2_gram30_run : box21932_2_gram29_left.bind (run row21932Orientation.signs 0 0x0) = box21932_2_gram29_left :=
  run_from_zero row21932Orientation.signs 0 box21932_2_gram29_left

private def box21932_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram29_left 0 0 2 4 (-93914355125242) false).map Grid.toRows)
private def box21932_2_gram30_left : Option (Grid 12) := box21932_2_gram30_leftRows.map Grid.ofRows
private theorem box21932_2_gram30_left_eq : splitChild? row21932Orientation.signs box21932_2_gram29_left 0 0 2 4 (-93914355125242) false = box21932_2_gram30_left := by decide +kernel

private def box21932_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram29_left 0 0 2 4 (-93914355125242) true).map Grid.toRows)
private def box21932_2_gram30_right : Option (Grid 12) := box21932_2_gram30_rightRows.map Grid.ofRows
private theorem box21932_2_gram30_right_eq : splitChild? row21932Orientation.signs box21932_2_gram29_left 0 0 2 4 (-93914355125242) true = box21932_2_gram30_right := by decide +kernel

private def box21932_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram30_left.bind (run row21932Orientation.signs 23 0x7164a0868693978198718671619097609160a674a27497649163a74386726372617260727642a342614270424321))).map Grid.toRows)
private def box21932_2_gram31_run0 : Option (Grid 12) := box21932_2_gram31_run0Rows.map Grid.ofRows
private theorem box21932_2_gram31_run0_eq : (box21932_2_gram30_left.bind (run row21932Orientation.signs 23 0x7164a0868693978198718671619097609160a674a27497649163a74386726372617260727642a342614270424321)) = box21932_2_gram31_run0 := by decide +kernel

private theorem box21932_2_gram31_run : box21932_2_gram30_left.bind (run row21932Orientation.signs 23 0x7164a0868693978198718671619097609160a674a27497649163a74386726372617260727642a342614270424321) = box21932_2_gram31_run0 :=
  box21932_2_gram31_run0_eq

private def box21932_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram31_run0 0 0 1 2 (88456779951058) false).map Grid.toRows)
private def box21932_2_gram31_left : Option (Grid 12) := box21932_2_gram31_leftRows.map Grid.ofRows
private theorem box21932_2_gram31_left_eq : splitChild? row21932Orientation.signs box21932_2_gram31_run0 0 0 1 2 (88456779951058) false = box21932_2_gram31_left := by decide +kernel

private def box21932_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram31_run0 0 0 1 2 (88456779951058) true).map Grid.toRows)
private def box21932_2_gram31_right : Option (Grid 12) := box21932_2_gram31_rightRows.map Grid.ofRows
private theorem box21932_2_gram31_right_eq : splitChild? row21932Orientation.signs box21932_2_gram31_run0 0 0 1 2 (88456779951058) true = box21932_2_gram31_right := by decide +kernel

private def box21932_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram31_left.bind (run row21932Orientation.signs 32 0xa9b5a974a7549573a753a5329781987197617321946095baa5b9a9b5a574a274716495739163a743a24363726172a342734271426142a53275328132978198719571a241823140315421732153214321a9603210))).map Grid.toRows)
private def box21932_2_gram32_run0 : Option (Grid 12) := box21932_2_gram32_run0Rows.map Grid.ofRows
private theorem box21932_2_gram32_run0_eq : (box21932_2_gram31_left.bind (run row21932Orientation.signs 32 0xa9b5a974a7549573a753a5329781987197617321946095baa5b9a9b5a574a274716495739163a743a24363726172a342734271426142a53275328132978198719571a241823140315421732153214321a9603210)) = box21932_2_gram32_run0 := by decide +kernel

private def box21932_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram32_run0.bind (run row21932Orientation.signs 10 0xa9b5a974a7549573a753a5329781987197617321))).map Grid.toRows)
private def box21932_2_gram32_run32 : Option (Grid 12) := box21932_2_gram32_run32Rows.map Grid.ofRows
private theorem box21932_2_gram32_run32_eq : (box21932_2_gram32_run0.bind (run row21932Orientation.signs 10 0xa9b5a974a7549573a753a5329781987197617321)) = box21932_2_gram32_run32 := by decide +kernel

private theorem box21932_2_gram32_run : box21932_2_gram31_left.bind (run row21932Orientation.signs 42 0xa9b5a974a7549573a753a5329781987197617321946095baa5b9a9b5a574a274716495739163a743a24363726172a342734271426142a53275328132978198719571a241823140315421732153214321a9603210) = box21932_2_gram32_run32 :=
  run_from_eq row21932Orientation.signs 32 10 0xa9b5a974a7549573a753a5329781987197617321946095baa5b9a9b5a574a274716495739163a743a24363726172a342734271426142a53275328132978198719571a241823140315421732153214321a9603210 box21932_2_gram32_run0_eq (box21932_2_gram32_run32_eq)

def box21932_2_gram32 : Tree 12 := .close 42 0xa9b5a974a7549573a753a5329781987197617321946095baa5b9a9b5a574a274716495739163a743a24363726172a342734271426142a53275328132978198719571a241823140315421732153214321a9603210
private theorem box21932_2_gram32_checked : box21932_2_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram32_run (by decide +kernel)

private def box21932_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram31_right.bind (run row21932Orientation.signs 17 0x63a9a396a9b5a674a5749573a7536372a34275325421732153214321a96021303210))).map Grid.toRows)
private def box21932_2_gram33_run0 : Option (Grid 12) := box21932_2_gram33_run0Rows.map Grid.ofRows
private theorem box21932_2_gram33_run0_eq : (box21932_2_gram31_right.bind (run row21932Orientation.signs 17 0x63a9a396a9b5a674a5749573a7536372a34275325421732153214321a96021303210)) = box21932_2_gram33_run0 := by decide +kernel

private theorem box21932_2_gram33_run : box21932_2_gram31_right.bind (run row21932Orientation.signs 17 0x63a9a396a9b5a674a5749573a7536372a34275325421732153214321a96021303210) = box21932_2_gram33_run0 :=
  box21932_2_gram33_run0_eq

def box21932_2_gram33 : Tree 12 := .close 17 0x63a9a396a9b5a674a5749573a7536372a34275325421732153214321a96021303210
private theorem box21932_2_gram33_checked : box21932_2_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box21932_2_gram33_run (by decide +kernel)

def box21932_2_gram31 : Tree 12 := .split 23 0x7164a0868693978198718671619097609160a674a27497649163a74386726372617260727642a342614270424321 1 2 (88456779951058) box21932_2_gram32 box21932_2_gram33
private theorem box21932_2_gram31_checked : box21932_2_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box21932_2_gram31_run box21932_2_gram31_left_eq box21932_2_gram31_right_eq box21932_2_gram32_checked box21932_2_gram33_checked

private def box21932_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram30_right.bind (run row21932Orientation.signs 32 0xa960a286a086813282718021813286719571827186939762813298718271976094609240716491639762a34261424051542194609240a274a7436372617260727642734271427042543240314321))).map Grid.toRows)
private def box21932_2_gram34_run0 : Option (Grid 12) := box21932_2_gram34_run0Rows.map Grid.ofRows
private theorem box21932_2_gram34_run0_eq : (box21932_2_gram30_right.bind (run row21932Orientation.signs 32 0xa960a286a086813282718021813286719571827186939762813298718271976094609240716491639762a34261424051542194609240a274a7436372617260727642734271427042543240314321)) = box21932_2_gram34_run0 := by decide +kernel

private def box21932_2_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram34_run0.bind (run row21932Orientation.signs 7 0xa960a286a0868132827180218132))).map Grid.toRows)
private def box21932_2_gram34_run32 : Option (Grid 12) := box21932_2_gram34_run32Rows.map Grid.ofRows
private theorem box21932_2_gram34_run32_eq : (box21932_2_gram34_run0.bind (run row21932Orientation.signs 7 0xa960a286a0868132827180218132)) = box21932_2_gram34_run32 := by decide +kernel

private theorem box21932_2_gram34_run : box21932_2_gram30_right.bind (run row21932Orientation.signs 39 0xa960a286a086813282718021813286719571827186939762813298718271976094609240716491639762a34261424051542194609240a274a7436372617260727642734271427042543240314321) = box21932_2_gram34_run32 :=
  run_from_eq row21932Orientation.signs 32 7 0xa960a286a086813282718021813286719571827186939762813298718271976094609240716491639762a34261424051542194609240a274a7436372617260727642734271427042543240314321 box21932_2_gram34_run0_eq (box21932_2_gram34_run32_eq)

private def box21932_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram34_run32 0 0 1 2 (88456779951058) false).map Grid.toRows)
private def box21932_2_gram34_left : Option (Grid 12) := box21932_2_gram34_leftRows.map Grid.ofRows
private theorem box21932_2_gram34_left_eq : splitChild? row21932Orientation.signs box21932_2_gram34_run32 0 0 1 2 (88456779951058) false = box21932_2_gram34_left := by decide +kernel

private def box21932_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram34_run32 0 0 1 2 (88456779951058) true).map Grid.toRows)
private def box21932_2_gram34_right : Option (Grid 12) := box21932_2_gram34_rightRows.map Grid.ofRows
private theorem box21932_2_gram34_right_eq : splitChild? row21932Orientation.signs box21932_2_gram34_run32 0 0 1 2 (88456779951058) true = box21932_2_gram34_right := by decide +kernel

private def box21932_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram34_left.bind (run row21932Orientation.signs 32 0x90646054659354939083985394538532803298718271659095baa5b9a587a9b5a743954385327532813295718271976173219460a940a5b9a587a086a9b5a67471648693a743954391439043637260726542734261427042a532853275328132803282714051542173215321432150213210))).map Grid.toRows)
private def box21932_2_gram35_run0 : Option (Grid 12) := box21932_2_gram35_run0Rows.map Grid.ofRows
private theorem box21932_2_gram35_run0_eq : (box21932_2_gram34_left.bind (run row21932Orientation.signs 32 0x90646054659354939083985394538532803298718271659095baa5b9a587a9b5a743954385327532813295718271976173219460a940a5b9a587a086a9b5a67471648693a743954391439043637260726542734261427042a532853275328132803282714051542173215321432150213210)) = box21932_2_gram35_run0 := by decide +kernel

private def box21932_2_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram35_run0.bind (run row21932Orientation.signs 25 0x90646054659354939083985394538532803298718271659095baa5b9a587a9b5a74395438532753281329571827197617321))).map Grid.toRows)
private def box21932_2_gram35_run32 : Option (Grid 12) := box21932_2_gram35_run32Rows.map Grid.ofRows
private theorem box21932_2_gram35_run32_eq : (box21932_2_gram35_run0.bind (run row21932Orientation.signs 25 0x90646054659354939083985394538532803298718271659095baa5b9a587a9b5a74395438532753281329571827197617321)) = box21932_2_gram35_run32 := by decide +kernel

private theorem box21932_2_gram35_run : box21932_2_gram34_left.bind (run row21932Orientation.signs 57 0x90646054659354939083985394538532803298718271659095baa5b9a587a9b5a743954385327532813295718271976173219460a940a5b9a587a086a9b5a67471648693a743954391439043637260726542734261427042a532853275328132803282714051542173215321432150213210) = box21932_2_gram35_run32 :=
  run_from_eq row21932Orientation.signs 32 25 0x90646054659354939083985394538532803298718271659095baa5b9a587a9b5a743954385327532813295718271976173219460a940a5b9a587a086a9b5a67471648693a743954391439043637260726542734261427042a532853275328132803282714051542173215321432150213210 box21932_2_gram35_run0_eq (box21932_2_gram35_run32_eq)

def box21932_2_gram35 : Tree 12 := .close 57 0x90646054659354939083985394538532803298718271659095baa5b9a587a9b5a743954385327532813295718271976173219460a940a5b9a587a086a9b5a67471648693a743954391439043637260726542734261427042a532853275328132803282714051542173215321432150213210
private theorem box21932_2_gram35_checked : box21932_2_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram34_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram35_run (by decide +kernel)

private def box21932_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram34_right.bind (run row21932Orientation.signs 24 0x945354215321432194602130321095baa5b9a9b5a574a5739573a753a342734275325421732153214321402121303210))).map Grid.toRows)
private def box21932_2_gram36_run0 : Option (Grid 12) := box21932_2_gram36_run0Rows.map Grid.ofRows
private theorem box21932_2_gram36_run0_eq : (box21932_2_gram34_right.bind (run row21932Orientation.signs 24 0x945354215321432194602130321095baa5b9a9b5a574a5739573a753a342734275325421732153214321402121303210)) = box21932_2_gram36_run0 := by decide +kernel

private theorem box21932_2_gram36_run : box21932_2_gram34_right.bind (run row21932Orientation.signs 24 0x945354215321432194602130321095baa5b9a9b5a574a5739573a753a342734275325421732153214321402121303210) = box21932_2_gram36_run0 :=
  box21932_2_gram36_run0_eq

def box21932_2_gram36 : Tree 12 := .close 24 0x945354215321432194602130321095baa5b9a9b5a574a5739573a753a342734275325421732153214321402121303210
private theorem box21932_2_gram36_checked : box21932_2_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box21932_2_gram36_run (by decide +kernel)

def box21932_2_gram34 : Tree 12 := .split 39 0xa960a286a086813282718021813286719571827186939762813298718271976094609240716491639762a34261424051542194609240a274a7436372617260727642734271427042543240314321 1 2 (88456779951058) box21932_2_gram35 box21932_2_gram36
private theorem box21932_2_gram34_checked : box21932_2_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box21932_2_gram34_run box21932_2_gram34_left_eq box21932_2_gram34_right_eq box21932_2_gram35_checked box21932_2_gram36_checked

def box21932_2_gram30 : Tree 12 := .split 0 0x0 2 4 (-93914355125242) box21932_2_gram31 box21932_2_gram34
private theorem box21932_2_gram30_checked : box21932_2_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram29_left = true :=
  Tree.checkToFrom_split_eq box21932_2_gram30_run box21932_2_gram30_left_eq box21932_2_gram30_right_eq box21932_2_gram31_checked box21932_2_gram34_checked

private def box21932_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram29_right.bind (run row21932Orientation.signs 2 0x61727642))).map Grid.toRows)
private def box21932_2_gram37_run0 : Option (Grid 12) := box21932_2_gram37_run0Rows.map Grid.ofRows
private theorem box21932_2_gram37_run0_eq : (box21932_2_gram29_right.bind (run row21932Orientation.signs 2 0x61727642)) = box21932_2_gram37_run0 := by decide +kernel

private theorem box21932_2_gram37_run : box21932_2_gram29_right.bind (run row21932Orientation.signs 2 0x61727642) = box21932_2_gram37_run0 :=
  box21932_2_gram37_run0_eq

private def box21932_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram37_run0 0 0 2 4 (-71582690781998) false).map Grid.toRows)
private def box21932_2_gram37_left : Option (Grid 12) := box21932_2_gram37_leftRows.map Grid.ofRows
private theorem box21932_2_gram37_left_eq : splitChild? row21932Orientation.signs box21932_2_gram37_run0 0 0 2 4 (-71582690781998) false = box21932_2_gram37_left := by decide +kernel

private def box21932_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram37_run0 0 0 2 4 (-71582690781998) true).map Grid.toRows)
private def box21932_2_gram37_right : Option (Grid 12) := box21932_2_gram37_rightRows.map Grid.ofRows
private theorem box21932_2_gram37_right_eq : splitChild? row21932Orientation.signs box21932_2_gram37_run0 0 0 2 4 (-71582690781998) true = box21932_2_gram37_right := by decide +kernel

private def box21932_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram37_left.bind (run row21932Orientation.signs 18 0xa940a08681328032867182719460a2747164a74386726072764261427042405154214321))).map Grid.toRows)
private def box21932_2_gram38_run0 : Option (Grid 12) := box21932_2_gram38_run0Rows.map Grid.ofRows
private theorem box21932_2_gram38_run0_eq : (box21932_2_gram37_left.bind (run row21932Orientation.signs 18 0xa940a08681328032867182719460a2747164a74386726072764261427042405154214321)) = box21932_2_gram38_run0 := by decide +kernel

private theorem box21932_2_gram38_run : box21932_2_gram37_left.bind (run row21932Orientation.signs 18 0xa940a08681328032867182719460a2747164a74386726072764261427042405154214321) = box21932_2_gram38_run0 :=
  box21932_2_gram38_run0_eq

private def box21932_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram38_run0 0 0 1 2 (88456779951058) false).map Grid.toRows)
private def box21932_2_gram38_left : Option (Grid 12) := box21932_2_gram38_leftRows.map Grid.ofRows
private theorem box21932_2_gram38_left_eq : splitChild? row21932Orientation.signs box21932_2_gram38_run0 0 0 1 2 (88456779951058) false = box21932_2_gram38_left := by decide +kernel

private def box21932_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram38_run0 0 0 1 2 (88456779951058) true).map Grid.toRows)
private def box21932_2_gram38_right : Option (Grid 12) := box21932_2_gram38_rightRows.map Grid.ofRows
private theorem box21932_2_gram38_right_eq : splitChild? row21932Orientation.signs box21932_2_gram38_run0 0 0 1 2 (88456779951058) true = box21932_2_gram38_right := by decide +kernel

private def box21932_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram38_left.bind (run row21932Orientation.signs 32 0xa593a953a382a342a251a94095baa5b9a586a186a086a9b5a584a284867495438532843286718271954165419460a940a586a08686747164a154904365426142604285328432813280328271405154215321432150213210))).map Grid.toRows)
private def box21932_2_gram39_run0 : Option (Grid 12) := box21932_2_gram39_run0Rows.map Grid.ofRows
private theorem box21932_2_gram39_run0_eq : (box21932_2_gram38_left.bind (run row21932Orientation.signs 32 0xa593a953a382a342a251a94095baa5b9a586a186a086a9b5a584a284867495438532843286718271954165419460a940a586a08686747164a154904365426142604285328432813280328271405154215321432150213210)) = box21932_2_gram39_run0 := by decide +kernel

private def box21932_2_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram39_run0.bind (run row21932Orientation.signs 12 0xa593a953a382a342a251a94095baa5b9a586a186a086a9b5))).map Grid.toRows)
private def box21932_2_gram39_run32 : Option (Grid 12) := box21932_2_gram39_run32Rows.map Grid.ofRows
private theorem box21932_2_gram39_run32_eq : (box21932_2_gram39_run0.bind (run row21932Orientation.signs 12 0xa593a953a382a342a251a94095baa5b9a586a186a086a9b5)) = box21932_2_gram39_run32 := by decide +kernel

private theorem box21932_2_gram39_run : box21932_2_gram38_left.bind (run row21932Orientation.signs 44 0xa593a953a382a342a251a94095baa5b9a586a186a086a9b5a584a284867495438532843286718271954165419460a940a586a08686747164a154904365426142604285328432813280328271405154215321432150213210) = box21932_2_gram39_run32 :=
  run_from_eq row21932Orientation.signs 32 12 0xa593a953a382a342a251a94095baa5b9a586a186a086a9b5a584a284867495438532843286718271954165419460a940a586a08686747164a154904365426142604285328432813280328271405154215321432150213210 box21932_2_gram39_run0_eq (box21932_2_gram39_run32_eq)

def box21932_2_gram39 : Tree 12 := .close 44 0xa593a953a382a342a251a94095baa5b9a586a186a086a9b5a584a284867495438532843286718271954165419460a940a586a08686747164a154904365426142604285328432813280328271405154215321432150213210
private theorem box21932_2_gram39_checked : box21932_2_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram39_run (by decide +kernel)

private def box21932_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram38_right.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a574a7539543a3428532753282717321532143219460a94021303210a5b9a086a9b5a065a274a573a7439543904386726542a342734271426042753281328271405195415421732153214321502121303210))).map Grid.toRows)
private def box21932_2_gram40_run0 : Option (Grid 12) := box21932_2_gram40_run0Rows.map Grid.ofRows
private theorem box21932_2_gram40_run0_eq : (box21932_2_gram38_right.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a574a7539543a3428532753282717321532143219460a94021303210a5b9a086a9b5a065a274a573a7439543904386726542a342734271426042753281328271405195415421732153214321502121303210)) = box21932_2_gram40_run0 := by decide +kernel

private def box21932_2_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram40_run0.bind (run row21932Orientation.signs 13 0x95baa5b9a587a9b5a574a7539543a34285327532827173215321))).map Grid.toRows)
private def box21932_2_gram40_run32 : Option (Grid 12) := box21932_2_gram40_run32Rows.map Grid.ofRows
private theorem box21932_2_gram40_run32_eq : (box21932_2_gram40_run0.bind (run row21932Orientation.signs 13 0x95baa5b9a587a9b5a574a7539543a34285327532827173215321)) = box21932_2_gram40_run32 := by decide +kernel

private theorem box21932_2_gram40_run : box21932_2_gram38_right.bind (run row21932Orientation.signs 45 0x95baa5b9a587a9b5a574a7539543a3428532753282717321532143219460a94021303210a5b9a086a9b5a065a274a573a7439543904386726542a342734271426042753281328271405195415421732153214321502121303210) = box21932_2_gram40_run32 :=
  run_from_eq row21932Orientation.signs 32 13 0x95baa5b9a587a9b5a574a7539543a3428532753282717321532143219460a94021303210a5b9a086a9b5a065a274a573a7439543904386726542a342734271426042753281328271405195415421732153214321502121303210 box21932_2_gram40_run0_eq (box21932_2_gram40_run32_eq)

def box21932_2_gram40 : Tree 12 := .close 45 0x95baa5b9a587a9b5a574a7539543a3428532753282717321532143219460a94021303210a5b9a086a9b5a065a274a573a7439543904386726542a342734271426042753281328271405195415421732153214321502121303210
private theorem box21932_2_gram40_checked : box21932_2_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box21932_2_gram40_run (by decide +kernel)

def box21932_2_gram38 : Tree 12 := .split 18 0xa940a08681328032867182719460a2747164a74386726072764261427042405154214321 1 2 (88456779951058) box21932_2_gram39 box21932_2_gram40
private theorem box21932_2_gram38_checked : box21932_2_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box21932_2_gram38_run box21932_2_gram38_left_eq box21932_2_gram38_right_eq box21932_2_gram39_checked box21932_2_gram40_checked

private def box21932_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram37_right.bind (run row21932Orientation.signs 26 0xa940a186a086867180218132827181328271946090438132827194608674a2647164607276427342614270424051842154214321))).map Grid.toRows)
private def box21932_2_gram41_run0 : Option (Grid 12) := box21932_2_gram41_run0Rows.map Grid.ofRows
private theorem box21932_2_gram41_run0_eq : (box21932_2_gram37_right.bind (run row21932Orientation.signs 26 0xa940a186a086867180218132827181328271946090438132827194608674a2647164607276427342614270424051842154214321)) = box21932_2_gram41_run0 := by decide +kernel

private theorem box21932_2_gram41_run : box21932_2_gram37_right.bind (run row21932Orientation.signs 26 0xa940a186a086867180218132827181328271946090438132827194608674a2647164607276427342614270424051842154214321) = box21932_2_gram41_run0 :=
  box21932_2_gram41_run0_eq

private def box21932_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram41_run0 0 0 1 2 (88456779951058) false).map Grid.toRows)
private def box21932_2_gram41_left : Option (Grid 12) := box21932_2_gram41_leftRows.map Grid.ofRows
private theorem box21932_2_gram41_left_eq : splitChild? row21932Orientation.signs box21932_2_gram41_run0 0 0 1 2 (88456779951058) false = box21932_2_gram41_left := by decide +kernel

private def box21932_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram41_run0 0 0 1 2 (88456779951058) true).map Grid.toRows)
private def box21932_2_gram41_right : Option (Grid 12) := box21932_2_gram41_rightRows.map Grid.ofRows
private theorem box21932_2_gram41_right_eq : splitChild? row21932Orientation.signs box21932_2_gram41_run0 0 0 1 2 (88456779951058) true = box21932_2_gram41_right := by decide +kernel

private def box21932_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram41_left.bind (run row21932Orientation.signs 21 0xa096a9b5a05495baa5b9a586a9b5a065a584867495439043853284328271a54165415421532143213210))).map Grid.toRows)
private def box21932_2_gram42_run0 : Option (Grid 12) := box21932_2_gram42_run0Rows.map Grid.ofRows
private theorem box21932_2_gram42_run0_eq : (box21932_2_gram41_left.bind (run row21932Orientation.signs 21 0xa096a9b5a05495baa5b9a586a9b5a065a584867495439043853284328271a54165415421532143213210)) = box21932_2_gram42_run0 := by decide +kernel

private theorem box21932_2_gram42_run : box21932_2_gram41_left.bind (run row21932Orientation.signs 21 0xa096a9b5a05495baa5b9a586a9b5a065a584867495439043853284328271a54165415421532143213210) = box21932_2_gram42_run0 :=
  box21932_2_gram42_run0_eq

def box21932_2_gram42 : Tree 12 := .close 21 0xa096a9b5a05495baa5b9a586a9b5a065a584867495439043853284328271a54165415421532143213210
private theorem box21932_2_gram42_checked : box21932_2_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram41_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram42_run (by decide +kernel)

private def box21932_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram41_right.bind (run row21932Orientation.signs 32 0xa283a253a382a3428271a25153214321a540a24021303210a5b9a186a086a9b58675a065a58486747164a1549543657265426142853275328432813282714051a54195415421732153214321502121303210))).map Grid.toRows)
private def box21932_2_gram43_run0 : Option (Grid 12) := box21932_2_gram43_run0Rows.map Grid.ofRows
private theorem box21932_2_gram43_run0_eq : (box21932_2_gram41_right.bind (run row21932Orientation.signs 32 0xa283a253a382a3428271a25153214321a540a24021303210a5b9a186a086a9b58675a065a58486747164a1549543657265426142853275328432813282714051a54195415421732153214321502121303210)) = box21932_2_gram43_run0 := by decide +kernel

private def box21932_2_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram43_run0.bind (run row21932Orientation.signs 9 0xa283a253a382a3428271a25153214321a540))).map Grid.toRows)
private def box21932_2_gram43_run32 : Option (Grid 12) := box21932_2_gram43_run32Rows.map Grid.ofRows
private theorem box21932_2_gram43_run32_eq : (box21932_2_gram43_run0.bind (run row21932Orientation.signs 9 0xa283a253a382a3428271a25153214321a540)) = box21932_2_gram43_run32 := by decide +kernel

private theorem box21932_2_gram43_run : box21932_2_gram41_right.bind (run row21932Orientation.signs 41 0xa283a253a382a3428271a25153214321a540a24021303210a5b9a186a086a9b58675a065a58486747164a1549543657265426142853275328432813282714051a54195415421732153214321502121303210) = box21932_2_gram43_run32 :=
  run_from_eq row21932Orientation.signs 32 9 0xa283a253a382a3428271a25153214321a540a24021303210a5b9a186a086a9b58675a065a58486747164a1549543657265426142853275328432813282714051a54195415421732153214321502121303210 box21932_2_gram43_run0_eq (box21932_2_gram43_run32_eq)

def box21932_2_gram43 : Tree 12 := .close 41 0xa283a253a382a3428271a25153214321a540a24021303210a5b9a186a086a9b58675a065a58486747164a1549543657265426142853275328432813282714051a54195415421732153214321502121303210
private theorem box21932_2_gram43_checked : box21932_2_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box21932_2_gram43_run (by decide +kernel)

def box21932_2_gram41 : Tree 12 := .split 26 0xa940a186a086867180218132827181328271946090438132827194608674a2647164607276427342614270424051842154214321 1 2 (88456779951058) box21932_2_gram42 box21932_2_gram43
private theorem box21932_2_gram41_checked : box21932_2_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram37_right = true :=
  Tree.checkToFrom_split_eq box21932_2_gram41_run box21932_2_gram41_left_eq box21932_2_gram41_right_eq box21932_2_gram42_checked box21932_2_gram43_checked

def box21932_2_gram37 : Tree 12 := .split 2 0x61727642 2 4 (-71582690781998) box21932_2_gram38 box21932_2_gram41
private theorem box21932_2_gram37_checked : box21932_2_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box21932_2_gram37_run box21932_2_gram37_left_eq box21932_2_gram37_right_eq box21932_2_gram38_checked box21932_2_gram41_checked

def box21932_2_gram29 : Tree 12 := .split 19 0x7532543280327032827173214321502121303210213032104372213032102130321021303210 2 4 (-82748522953620) box21932_2_gram30 box21932_2_gram37
theorem box21932_2_gram29_checked : box21932_2_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_2_gram29_run box21932_2_gram29_left_eq box21932_2_gram29_right_eq box21932_2_gram30_checked box21932_2_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
