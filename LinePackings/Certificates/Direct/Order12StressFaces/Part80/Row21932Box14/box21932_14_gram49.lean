module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.Bounds

/-! # Gram checks for row 21932 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram15_right.bind (run row21932Orientation.signs 16 0x2130321081325371827182312130321043727132213032102130321021303210))).map Grid.toRows)
private def box21932_14_gram49_run0 : Option (Grid 12) := box21932_14_gram49_run0Rows.map Grid.ofRows
private theorem box21932_14_gram49_run0_eq : (box21932_14_gram15_right.bind (run row21932Orientation.signs 16 0x2130321081325371827182312130321043727132213032102130321021303210)) = box21932_14_gram49_run0 := by decide +kernel

private theorem box21932_14_gram49_run : box21932_14_gram15_right.bind (run row21932Orientation.signs 16 0x2130321081325371827182312130321043727132213032102130321021303210) = box21932_14_gram49_run0 :=
  box21932_14_gram49_run0_eq

private def box21932_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram49_run0 0 0 2 4 (-86776338464736) false).map Grid.toRows)
private def box21932_14_gram49_left : Option (Grid 12) := box21932_14_gram49_leftRows.map Grid.ofRows
private theorem box21932_14_gram49_left_eq : splitChild? row21932Orientation.signs box21932_14_gram49_run0 0 0 2 4 (-86776338464736) false = box21932_14_gram49_left := by decide +kernel

private def box21932_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram49_run0 0 0 2 4 (-86776338464736) true).map Grid.toRows)
private def box21932_14_gram49_right : Option (Grid 12) := box21932_14_gram49_rightRows.map Grid.ofRows
private theorem box21932_14_gram49_right_eq : splitChild? row21932Orientation.signs box21932_14_gram49_run0 0 0 2 4 (-86776338464736) true = box21932_14_gram49_right := by decide +kernel

private def box21932_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram49_left.bind (run row21932Orientation.signs 5 0x9460a274a74343724321))).map Grid.toRows)
private def box21932_14_gram50_run0 : Option (Grid 12) := box21932_14_gram50_run0Rows.map Grid.ofRows
private theorem box21932_14_gram50_run0_eq : (box21932_14_gram49_left.bind (run row21932Orientation.signs 5 0x9460a274a74343724321)) = box21932_14_gram50_run0 := by decide +kernel

private theorem box21932_14_gram50_run : box21932_14_gram49_left.bind (run row21932Orientation.signs 5 0x9460a274a74343724321) = box21932_14_gram50_run0 :=
  box21932_14_gram50_run0_eq

private def box21932_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram50_run0 0 0 1 2 (97519823419594) false).map Grid.toRows)
private def box21932_14_gram50_left : Option (Grid 12) := box21932_14_gram50_leftRows.map Grid.ofRows
private theorem box21932_14_gram50_left_eq : splitChild? row21932Orientation.signs box21932_14_gram50_run0 0 0 1 2 (97519823419594) false = box21932_14_gram50_left := by decide +kernel

private def box21932_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram50_run0 0 0 1 2 (97519823419594) true).map Grid.toRows)
private def box21932_14_gram50_right : Option (Grid 12) := box21932_14_gram50_rightRows.map Grid.ofRows
private theorem box21932_14_gram50_right_eq : splitChild? row21932Orientation.signs box21932_14_gram50_run0 0 0 1 2 (97519823419594) true = box21932_14_gram50_right := by decide +kernel

private def box21932_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram50_left.bind (run row21932Orientation.signs 11 0x81328271753281327132803270328231732153213210))).map Grid.toRows)
private def box21932_14_gram51_run0 : Option (Grid 12) := box21932_14_gram51_run0Rows.map Grid.ofRows
private theorem box21932_14_gram51_run0_eq : (box21932_14_gram50_left.bind (run row21932Orientation.signs 11 0x81328271753281327132803270328231732153213210)) = box21932_14_gram51_run0 := by decide +kernel

private theorem box21932_14_gram51_run : box21932_14_gram50_left.bind (run row21932Orientation.signs 11 0x81328271753281327132803270328231732153213210) = box21932_14_gram51_run0 :=
  box21932_14_gram51_run0_eq

private def box21932_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram51_run0 0 0 2 4 (-96442667832407) false).map Grid.toRows)
private def box21932_14_gram51_left : Option (Grid 12) := box21932_14_gram51_leftRows.map Grid.ofRows
private theorem box21932_14_gram51_left_eq : splitChild? row21932Orientation.signs box21932_14_gram51_run0 0 0 2 4 (-96442667832407) false = box21932_14_gram51_left := by decide +kernel

private def box21932_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram51_run0 0 0 2 4 (-96442667832407) true).map Grid.toRows)
private def box21932_14_gram51_right : Option (Grid 12) := box21932_14_gram51_rightRows.map Grid.ofRows
private theorem box21932_14_gram51_right_eq : splitChild? row21932Orientation.signs box21932_14_gram51_run0 0 0 2 4 (-96442667832407) true = box21932_14_gram51_right := by decide +kernel

private def box21932_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram51_left.bind (run row21932Orientation.signs 25 0xa396a9b595baa5b9a9b59573a5329761a960a086a674a27497649163a24386726372617260727642a3426142a04270424321))).map Grid.toRows)
private def box21932_14_gram52_run0 : Option (Grid 12) := box21932_14_gram52_run0Rows.map Grid.ofRows
private theorem box21932_14_gram52_run0_eq : (box21932_14_gram51_left.bind (run row21932Orientation.signs 25 0xa396a9b595baa5b9a9b59573a5329761a960a086a674a27497649163a24386726372617260727642a3426142a04270424321)) = box21932_14_gram52_run0 := by decide +kernel

private theorem box21932_14_gram52_run : box21932_14_gram51_left.bind (run row21932Orientation.signs 25 0xa396a9b595baa5b9a9b59573a5329761a960a086a674a27497649163a24386726372617260727642a3426142a04270424321) = box21932_14_gram52_run0 :=
  box21932_14_gram52_run0_eq

def box21932_14_gram52 : Tree 12 := .close 25 0xa396a9b595baa5b9a9b59573a5329761a960a086a674a27497649163a24386726372617260727642a3426142a04270424321
private theorem box21932_14_gram52_checked : box21932_14_gram52.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram52_run (by decide +kernel)

private def box21932_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram51_right.bind (run row21932Orientation.signs 23 0xa960a08697618031916386726142a04281328271a674a27497646372617260727642704254328132827140314321))).map Grid.toRows)
private def box21932_14_gram53_run0 : Option (Grid 12) := box21932_14_gram53_run0Rows.map Grid.ofRows
private theorem box21932_14_gram53_run0_eq : (box21932_14_gram51_right.bind (run row21932Orientation.signs 23 0xa960a08697618031916386726142a04281328271a674a27497646372617260727642704254328132827140314321)) = box21932_14_gram53_run0 := by decide +kernel

private theorem box21932_14_gram53_run : box21932_14_gram51_right.bind (run row21932Orientation.signs 23 0xa960a08697618031916386726142a04281328271a674a27497646372617260727642704254328132827140314321) = box21932_14_gram53_run0 :=
  box21932_14_gram53_run0_eq

private def box21932_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram53_run0 0 0 1 2 (92645266371138) false).map Grid.toRows)
private def box21932_14_gram53_left : Option (Grid 12) := box21932_14_gram53_leftRows.map Grid.ofRows
private theorem box21932_14_gram53_left_eq : splitChild? row21932Orientation.signs box21932_14_gram53_run0 0 0 1 2 (92645266371138) false = box21932_14_gram53_left := by decide +kernel

private def box21932_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram53_run0 0 0 1 2 (92645266371138) true).map Grid.toRows)
private def box21932_14_gram53_right : Option (Grid 12) := box21932_14_gram53_rightRows.map Grid.ofRows
private theorem box21932_14_gram53_right_eq : splitChild? row21932Orientation.signs box21932_14_gram53_run0 0 0 1 2 (92645266371138) true = box21932_14_gram53_right := by decide +kernel

private def box21932_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram53_left.bind (run row21932Orientation.signs 32 0x6593653295baa5b963a9a587a9b585328271a96095baa5b9a587a086a9b59573867285328132827197618021a96095baa5b9a587a086a9b573859573916386726372853275328132803282719761a960a587a08673859163867263726542a34271426142853275328132803285318231732153213210))).map Grid.toRows)
private def box21932_14_gram54_run0 : Option (Grid 12) := box21932_14_gram54_run0Rows.map Grid.ofRows
private theorem box21932_14_gram54_run0_eq : (box21932_14_gram53_left.bind (run row21932Orientation.signs 32 0x6593653295baa5b963a9a587a9b585328271a96095baa5b9a587a086a9b59573867285328132827197618021a96095baa5b9a587a086a9b573859573916386726372853275328132803282719761a960a587a08673859163867263726542a34271426142853275328132803285318231732153213210)) = box21932_14_gram54_run0 := by decide +kernel

private def box21932_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram54_run0.bind (run row21932Orientation.signs 27 0x6593653295baa5b963a9a587a9b585328271a96095baa5b9a587a086a9b59573867285328132827197618021a96095baa5b9a587a086))).map Grid.toRows)
private def box21932_14_gram54_run32 : Option (Grid 12) := box21932_14_gram54_run32Rows.map Grid.ofRows
private theorem box21932_14_gram54_run32_eq : (box21932_14_gram54_run0.bind (run row21932Orientation.signs 27 0x6593653295baa5b963a9a587a9b585328271a96095baa5b9a587a086a9b59573867285328132827197618021a96095baa5b9a587a086)) = box21932_14_gram54_run32 := by decide +kernel

private theorem box21932_14_gram54_run : box21932_14_gram53_left.bind (run row21932Orientation.signs 59 0x6593653295baa5b963a9a587a9b585328271a96095baa5b9a587a086a9b59573867285328132827197618021a96095baa5b9a587a086a9b573859573916386726372853275328132803282719761a960a587a08673859163867263726542a34271426142853275328132803285318231732153213210) = box21932_14_gram54_run32 :=
  run_from_eq row21932Orientation.signs 32 27 0x6593653295baa5b963a9a587a9b585328271a96095baa5b9a587a086a9b59573867285328132827197618021a96095baa5b9a587a086a9b573859573916386726372853275328132803282719761a960a587a08673859163867263726542a34271426142853275328132803285318231732153213210 box21932_14_gram54_run0_eq (box21932_14_gram54_run32_eq)

def box21932_14_gram54 : Tree 12 := .close 59 0x6593653295baa5b963a9a587a9b585328271a96095baa5b9a587a086a9b59573867285328132827197618021a96095baa5b9a587a086a9b573859573916386726372853275328132803282719761a960a587a08673859163867263726542a34271426142853275328132803285318231732153213210
private theorem box21932_14_gram54_checked : box21932_14_gram54.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram54_run (by decide +kernel)

private def box21932_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram53_right.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a587a396a9b59573a532853282719761a96095baa5b9a587a086a9b57385a57395739163a743a24386726372a3426142853275328132713280328271853182317321532143213210))).map Grid.toRows)
private def box21932_14_gram55_run0 : Option (Grid 12) := box21932_14_gram55_run0Rows.map Grid.ofRows
private theorem box21932_14_gram55_run0_eq : (box21932_14_gram53_right.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a587a396a9b59573a532853282719761a96095baa5b9a587a086a9b57385a57395739163a743a24386726372a3426142853275328132713280328271853182317321532143213210)) = box21932_14_gram55_run0 := by decide +kernel

private def box21932_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram55_run0.bind (run row21932Orientation.signs 7 0x53baa5b9b3a9a587a396a9b59573))).map Grid.toRows)
private def box21932_14_gram55_run32 : Option (Grid 12) := box21932_14_gram55_run32Rows.map Grid.ofRows
private theorem box21932_14_gram55_run32_eq : (box21932_14_gram55_run0.bind (run row21932Orientation.signs 7 0x53baa5b9b3a9a587a396a9b59573)) = box21932_14_gram55_run32 := by decide +kernel

private theorem box21932_14_gram55_run : box21932_14_gram53_right.bind (run row21932Orientation.signs 39 0x53baa5b9b3a9a587a396a9b59573a532853282719761a96095baa5b9a587a086a9b57385a57395739163a743a24386726372a3426142853275328132713280328271853182317321532143213210) = box21932_14_gram55_run32 :=
  run_from_eq row21932Orientation.signs 32 7 0x53baa5b9b3a9a587a396a9b59573a532853282719761a96095baa5b9a587a086a9b57385a57395739163a743a24386726372a3426142853275328132713280328271853182317321532143213210 box21932_14_gram55_run0_eq (box21932_14_gram55_run32_eq)

def box21932_14_gram55 : Tree 12 := .close 39 0x53baa5b9b3a9a587a396a9b59573a532853282719761a96095baa5b9a587a086a9b57385a57395739163a743a24386726372a3426142853275328132713280328271853182317321532143213210
private theorem box21932_14_gram55_checked : box21932_14_gram55.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram55_run (by decide +kernel)

def box21932_14_gram53 : Tree 12 := .split 23 0xa960a08697618031916386726142a04281328271a674a27497646372617260727642704254328132827140314321 1 2 (92645266371138) box21932_14_gram54 box21932_14_gram55
private theorem box21932_14_gram53_checked : box21932_14_gram53.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram53_run box21932_14_gram53_left_eq box21932_14_gram53_right_eq box21932_14_gram54_checked box21932_14_gram55_checked

def box21932_14_gram51 : Tree 12 := .split 11 0x81328271753281327132803270328231732153213210 2 4 (-96442667832407) box21932_14_gram52 box21932_14_gram53
private theorem box21932_14_gram51_checked : box21932_14_gram51.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram51_run box21932_14_gram51_left_eq box21932_14_gram51_right_eq box21932_14_gram52_checked box21932_14_gram53_checked

private def box21932_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram50_right.bind (run row21932Orientation.signs 32 0xa396a9b5a674a7839573a38263729762764282719761423195baa5b9a587a287a9b573856174a783957385738273917343727642a3426142a532753281327132537197618231423197218521732153214321a960213092103210a2877385a6746174976482739163a243a04363724372617260727642a3426142a0427532813271327032853182314231403173215321432121303210))).map Grid.toRows)
private def box21932_14_gram56_run0 : Option (Grid 12) := box21932_14_gram56_run0Rows.map Grid.ofRows
private theorem box21932_14_gram56_run0_eq : (box21932_14_gram50_right.bind (run row21932Orientation.signs 32 0xa396a9b5a674a7839573a38263729762764282719761423195baa5b9a587a287a9b573856174a783957385738273917343727642a3426142a532753281327132537197618231423197218521732153214321a960213092103210a2877385a6746174976482739163a243a04363724372617260727642a3426142a0427532813271327032853182314231403173215321432121303210)) = box21932_14_gram56_run0 := by decide +kernel

private def box21932_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram56_run0.bind (run row21932Orientation.signs 32 0xa396a9b5a674a7839573a38263729762764282719761423195baa5b9a587a287a9b573856174a783957385738273917343727642a3426142a532753281327132537197618231423197218521732153214321a9602130))).map Grid.toRows)
private def box21932_14_gram56_run32 : Option (Grid 12) := box21932_14_gram56_run32Rows.map Grid.ofRows
private theorem box21932_14_gram56_run32_eq : (box21932_14_gram56_run0.bind (run row21932Orientation.signs 32 0xa396a9b5a674a7839573a38263729762764282719761423195baa5b9a587a287a9b573856174a783957385738273917343727642a3426142a532753281327132537197618231423197218521732153214321a9602130)) = box21932_14_gram56_run32 := by decide +kernel

private def box21932_14_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram56_run32.bind (run row21932Orientation.signs 11 0xa396a9b5a674a7839573a38263729762764282719761))).map Grid.toRows)
private def box21932_14_gram56_run64 : Option (Grid 12) := box21932_14_gram56_run64Rows.map Grid.ofRows
private theorem box21932_14_gram56_run64_eq : (box21932_14_gram56_run32.bind (run row21932Orientation.signs 11 0xa396a9b5a674a7839573a38263729762764282719761)) = box21932_14_gram56_run64 := by decide +kernel

private theorem box21932_14_gram56_run : box21932_14_gram50_right.bind (run row21932Orientation.signs 75 0xa396a9b5a674a7839573a38263729762764282719761423195baa5b9a587a287a9b573856174a783957385738273917343727642a3426142a532753281327132537197618231423197218521732153214321a960213092103210a2877385a6746174976482739163a243a04363724372617260727642a3426142a0427532813271327032853182314231403173215321432121303210) = box21932_14_gram56_run64 :=
  run_from_eq row21932Orientation.signs 32 43 0xa396a9b5a674a7839573a38263729762764282719761423195baa5b9a587a287a9b573856174a783957385738273917343727642a3426142a532753281327132537197618231423197218521732153214321a960213092103210a2877385a6746174976482739163a243a04363724372617260727642a3426142a0427532813271327032853182314231403173215321432121303210 box21932_14_gram56_run0_eq (run_from_eq row21932Orientation.signs 32 11 0xa396a9b5a674a7839573a38263729762764282719761423195baa5b9a587a287a9b573856174a783957385738273917343727642a3426142a532753281327132537197618231423197218521732153214321a9602130 box21932_14_gram56_run32_eq (box21932_14_gram56_run64_eq))

def box21932_14_gram56 : Tree 12 := .close 75 0xa396a9b5a674a7839573a38263729762764282719761423195baa5b9a587a287a9b573856174a783957385738273917343727642a3426142a532753281327132537197618231423197218521732153214321a960213092103210a2877385a6746174976482739163a243a04363724372617260727642a3426142a0427532813271327032853182314231403173215321432121303210
private theorem box21932_14_gram56_checked : box21932_14_gram56.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram56_run (by decide +kernel)

def box21932_14_gram50 : Tree 12 := .split 5 0x9460a274a74343724321 1 2 (97519823419594) box21932_14_gram51 box21932_14_gram56
private theorem box21932_14_gram50_checked : box21932_14_gram50.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram50_run box21932_14_gram50_left_eq box21932_14_gram50_right_eq box21932_14_gram51_checked box21932_14_gram56_checked

private def box21932_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram49_right.bind (run row21932Orientation.signs 9 0x976494608132827176428132827154314321))).map Grid.toRows)
private def box21932_14_gram57_run0 : Option (Grid 12) := box21932_14_gram57_run0Rows.map Grid.ofRows
private theorem box21932_14_gram57_run0_eq : (box21932_14_gram49_right.bind (run row21932Orientation.signs 9 0x976494608132827176428132827154314321)) = box21932_14_gram57_run0 := by decide +kernel

private theorem box21932_14_gram57_run : box21932_14_gram49_right.bind (run row21932Orientation.signs 9 0x976494608132827176428132827154314321) = box21932_14_gram57_run0 :=
  box21932_14_gram57_run0_eq

private def box21932_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram57_run0 0 0 1 2 (97519823419594) false).map Grid.toRows)
private def box21932_14_gram57_left : Option (Grid 12) := box21932_14_gram57_leftRows.map Grid.ofRows
private theorem box21932_14_gram57_left_eq : splitChild? row21932Orientation.signs box21932_14_gram57_run0 0 0 1 2 (97519823419594) false = box21932_14_gram57_left := by decide +kernel

private def box21932_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram57_run0 0 0 1 2 (97519823419594) true).map Grid.toRows)
private def box21932_14_gram57_right : Option (Grid 12) := box21932_14_gram57_rightRows.map Grid.ofRows
private theorem box21932_14_gram57_right_eq : splitChild? row21932Orientation.signs box21932_14_gram57_run0 0 0 1 2 (97519823419594) true = box21932_14_gram57_right := by decide +kernel

private def box21932_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram57_left.bind (run row21932Orientation.signs 8 0x81328271617281327032823150213210))).map Grid.toRows)
private def box21932_14_gram58_run0 : Option (Grid 12) := box21932_14_gram58_run0Rows.map Grid.ofRows
private theorem box21932_14_gram58_run0_eq : (box21932_14_gram57_left.bind (run row21932Orientation.signs 8 0x81328271617281327032823150213210)) = box21932_14_gram58_run0 := by decide +kernel

private theorem box21932_14_gram58_run : box21932_14_gram57_left.bind (run row21932Orientation.signs 8 0x81328271617281327032823150213210) = box21932_14_gram58_run0 :=
  box21932_14_gram58_run0_eq

private def box21932_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram58_run0 0 0 2 4 (-77110009097065) false).map Grid.toRows)
private def box21932_14_gram58_left : Option (Grid 12) := box21932_14_gram58_leftRows.map Grid.ofRows
private theorem box21932_14_gram58_left_eq : splitChild? row21932Orientation.signs box21932_14_gram58_run0 0 0 2 4 (-77110009097065) false = box21932_14_gram58_left := by decide +kernel

private def box21932_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram58_run0 0 0 2 4 (-77110009097065) true).map Grid.toRows)
private def box21932_14_gram58_right : Option (Grid 12) := box21932_14_gram58_rightRows.map Grid.ofRows
private theorem box21932_14_gram58_right_eq : splitChild? row21932Orientation.signs box21932_14_gram58_run0 0 0 2 4 (-77110009097065) true = box21932_14_gram58_right := by decide +kernel

private def box21932_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram58_left.bind (run row21932Orientation.signs 12 0xa04282719460a274a7436072764270428132827143214021))).map Grid.toRows)
private def box21932_14_gram59_run0 : Option (Grid 12) := box21932_14_gram59_run0Rows.map Grid.ofRows
private theorem box21932_14_gram59_run0_eq : (box21932_14_gram58_left.bind (run row21932Orientation.signs 12 0xa04282719460a274a7436072764270428132827143214021)) = box21932_14_gram59_run0 := by decide +kernel

private theorem box21932_14_gram59_run : box21932_14_gram58_left.bind (run row21932Orientation.signs 12 0xa04282719460a274a7436072764270428132827143214021) = box21932_14_gram59_run0 :=
  box21932_14_gram59_run0_eq

private def box21932_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram59_run0 0 0 1 2 (92645266371138) false).map Grid.toRows)
private def box21932_14_gram59_left : Option (Grid 12) := box21932_14_gram59_leftRows.map Grid.ofRows
private theorem box21932_14_gram59_left_eq : splitChild? row21932Orientation.signs box21932_14_gram59_run0 0 0 1 2 (92645266371138) false = box21932_14_gram59_left := by decide +kernel

private def box21932_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram59_run0 0 0 1 2 (92645266371138) true).map Grid.toRows)
private def box21932_14_gram59_right : Option (Grid 12) := box21932_14_gram59_rightRows.map Grid.ofRows
private theorem box21932_14_gram59_right_eq : splitChild? row21932Orientation.signs box21932_14_gram59_run0 0 0 1 2 (92645266371138) true = box21932_14_gram59_right := by decide +kernel

private def box21932_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram59_left.bind (run row21932Orientation.signs 32 0xa396a9b5a5b49543a6b094b0b4a0b690b49095baa5b9a3b9a0b9b0a995b7a587b375b765b065b7a485328271a9b0b6a0b4a0b690b490a960a640a0b9b7a8b865b06581328271b690a754b054b4a5a960a5b9a587a086a9b59573954386726372976285327532813282718021a96094609240a5b9a587a086a9b5b69573859573954392438672657260728532753281328032827197617021a9609460a587a08673859143b043904386726542a342714261428532753281328032853182314031542173215321432150213210))).map Grid.toRows)
private def box21932_14_gram60_run0 : Option (Grid 12) := box21932_14_gram60_run0Rows.map Grid.ofRows
private theorem box21932_14_gram60_run0_eq : (box21932_14_gram59_left.bind (run row21932Orientation.signs 32 0xa396a9b5a5b49543a6b094b0b4a0b690b49095baa5b9a3b9a0b9b0a995b7a587b375b765b065b7a485328271a9b0b6a0b4a0b690b490a960a640a0b9b7a8b865b06581328271b690a754b054b4a5a960a5b9a587a086a9b59573954386726372976285327532813282718021a96094609240a5b9a587a086a9b5b69573859573954392438672657260728532753281328032827197617021a9609460a587a08673859143b043904386726542a342714261428532753281328032853182314031542173215321432150213210)) = box21932_14_gram60_run0 := by decide +kernel

private def box21932_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram60_run0.bind (run row21932Orientation.signs 32 0xa396a9b5a5b49543a6b094b0b4a0b690b49095baa5b9a3b9a0b9b0a995b7a587b375b765b065b7a485328271a9b0b6a0b4a0b690b490a960a640a0b9b7a8b865b06581328271b690a754b054b4a5a960a5b9a587a086a9b59573954386726372976285327532813282718021a96094609240a5b9a587a086a9b5b69573859573954392438672657260728532))).map Grid.toRows)
private def box21932_14_gram60_run32 : Option (Grid 12) := box21932_14_gram60_run32Rows.map Grid.ofRows
private theorem box21932_14_gram60_run32_eq : (box21932_14_gram60_run0.bind (run row21932Orientation.signs 32 0xa396a9b5a5b49543a6b094b0b4a0b690b49095baa5b9a3b9a0b9b0a995b7a587b375b765b065b7a485328271a9b0b6a0b4a0b690b490a960a640a0b9b7a8b865b06581328271b690a754b054b4a5a960a5b9a587a086a9b59573954386726372976285327532813282718021a96094609240a5b9a587a086a9b5b69573859573954392438672657260728532)) = box21932_14_gram60_run32 := by decide +kernel

private def box21932_14_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram60_run32.bind (run row21932Orientation.signs 32 0xa396a9b5a5b49543a6b094b0b4a0b690b49095baa5b9a3b9a0b9b0a995b7a587b375b765b065b7a485328271a9b0b6a0b4a0b690b490a960a640a0b9b7a8b865b06581328271b690a754b054))).map Grid.toRows)
private def box21932_14_gram60_run64 : Option (Grid 12) := box21932_14_gram60_run64Rows.map Grid.ofRows
private theorem box21932_14_gram60_run64_eq : (box21932_14_gram60_run32.bind (run row21932Orientation.signs 32 0xa396a9b5a5b49543a6b094b0b4a0b690b49095baa5b9a3b9a0b9b0a995b7a587b375b765b065b7a485328271a9b0b6a0b4a0b690b490a960a640a0b9b7a8b865b06581328271b690a754b054)) = box21932_14_gram60_run64 := by decide +kernel

private def box21932_14_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram60_run64.bind (run row21932Orientation.signs 6 0xa396a9b5a5b49543a6b094b0))).map Grid.toRows)
private def box21932_14_gram60_run96 : Option (Grid 12) := box21932_14_gram60_run96Rows.map Grid.ofRows
private theorem box21932_14_gram60_run96_eq : (box21932_14_gram60_run64.bind (run row21932Orientation.signs 6 0xa396a9b5a5b49543a6b094b0)) = box21932_14_gram60_run96 := by decide +kernel

private theorem box21932_14_gram60_run : box21932_14_gram59_left.bind (run row21932Orientation.signs 102 0xa396a9b5a5b49543a6b094b0b4a0b690b49095baa5b9a3b9a0b9b0a995b7a587b375b765b065b7a485328271a9b0b6a0b4a0b690b490a960a640a0b9b7a8b865b06581328271b690a754b054b4a5a960a5b9a587a086a9b59573954386726372976285327532813282718021a96094609240a5b9a587a086a9b5b69573859573954392438672657260728532753281328032827197617021a9609460a587a08673859143b043904386726542a342714261428532753281328032853182314031542173215321432150213210) = box21932_14_gram60_run96 :=
  run_from_eq row21932Orientation.signs 32 70 0xa396a9b5a5b49543a6b094b0b4a0b690b49095baa5b9a3b9a0b9b0a995b7a587b375b765b065b7a485328271a9b0b6a0b4a0b690b490a960a640a0b9b7a8b865b06581328271b690a754b054b4a5a960a5b9a587a086a9b59573954386726372976285327532813282718021a96094609240a5b9a587a086a9b5b69573859573954392438672657260728532753281328032827197617021a9609460a587a08673859143b043904386726542a342714261428532753281328032853182314031542173215321432150213210 box21932_14_gram60_run0_eq (run_from_eq row21932Orientation.signs 32 38 0xa396a9b5a5b49543a6b094b0b4a0b690b49095baa5b9a3b9a0b9b0a995b7a587b375b765b065b7a485328271a9b0b6a0b4a0b690b490a960a640a0b9b7a8b865b06581328271b690a754b054b4a5a960a5b9a587a086a9b59573954386726372976285327532813282718021a96094609240a5b9a587a086a9b5b69573859573954392438672657260728532 box21932_14_gram60_run32_eq (run_from_eq row21932Orientation.signs 32 6 0xa396a9b5a5b49543a6b094b0b4a0b690b49095baa5b9a3b9a0b9b0a995b7a587b375b765b065b7a485328271a9b0b6a0b4a0b690b490a960a640a0b9b7a8b865b06581328271b690a754b054 box21932_14_gram60_run64_eq (box21932_14_gram60_run96_eq)))

def box21932_14_gram60 : Tree 12 := .close 102 0xa396a9b5a5b49543a6b094b0b4a0b690b49095baa5b9a3b9a0b9b0a995b7a587b375b765b065b7a485328271a9b0b6a0b4a0b690b490a960a640a0b9b7a8b865b06581328271b690a754b054b4a5a960a5b9a587a086a9b59573954386726372976285327532813282718021a96094609240a5b9a587a086a9b5b69573859573954392438672657260728532753281328032827197617021a9609460a587a08673859143b043904386726542a342714261428532753281328032853182314031542173215321432150213210
private theorem box21932_14_gram60_checked : box21932_14_gram60.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram60_run (by decide +kernel)

private def box21932_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram59_right.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b58521a960a64095baa5b9a587a086a9b5957386726072753285718271976180317021a960a640a5b9a587a086a9b57385957391638672657263726072853275328132713282719761803185217021a960a587a0867385807391639043867263726542714261427042853275328132827185318231403154217321532143213210))).map Grid.toRows)
private def box21932_14_gram61_run0 : Option (Grid 12) := box21932_14_gram61_run0Rows.map Grid.ofRows
private theorem box21932_14_gram61_run0_eq : (box21932_14_gram59_right.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b58521a960a64095baa5b9a587a086a9b5957386726072753285718271976180317021a960a640a5b9a587a086a9b57385957391638672657263726072853275328132713282719761803185217021a960a587a0867385807391639043867263726542714261427042853275328132827185318231403154217321532143213210)) = box21932_14_gram61_run0 := by decide +kernel

private def box21932_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram61_run0.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b58521a960a64095baa5b9a587a086a9b5957386726072753285718271976180317021a960a640a5b9a587a086a9b5738595739163867265726372607285327532))).map Grid.toRows)
private def box21932_14_gram61_run32 : Option (Grid 12) := box21932_14_gram61_run32Rows.map Grid.ofRows
private theorem box21932_14_gram61_run32_eq : (box21932_14_gram61_run0.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b58521a960a64095baa5b9a587a086a9b5957386726072753285718271976180317021a960a640a5b9a587a086a9b5738595739163867265726372607285327532)) = box21932_14_gram61_run32 := by decide +kernel

private def box21932_14_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram61_run32.bind (run row21932Orientation.signs 5 0x659395baa5b9a587a9b5))).map Grid.toRows)
private def box21932_14_gram61_run64 : Option (Grid 12) := box21932_14_gram61_run64Rows.map Grid.ofRows
private theorem box21932_14_gram61_run64_eq : (box21932_14_gram61_run32.bind (run row21932Orientation.signs 5 0x659395baa5b9a587a9b5)) = box21932_14_gram61_run64 := by decide +kernel

private theorem box21932_14_gram61_run : box21932_14_gram59_right.bind (run row21932Orientation.signs 69 0x659395baa5b9a587a9b58521a960a64095baa5b9a587a086a9b5957386726072753285718271976180317021a960a640a5b9a587a086a9b57385957391638672657263726072853275328132713282719761803185217021a960a587a0867385807391639043867263726542714261427042853275328132827185318231403154217321532143213210) = box21932_14_gram61_run64 :=
  run_from_eq row21932Orientation.signs 32 37 0x659395baa5b9a587a9b58521a960a64095baa5b9a587a086a9b5957386726072753285718271976180317021a960a640a5b9a587a086a9b57385957391638672657263726072853275328132713282719761803185217021a960a587a0867385807391639043867263726542714261427042853275328132827185318231403154217321532143213210 box21932_14_gram61_run0_eq (run_from_eq row21932Orientation.signs 32 5 0x659395baa5b9a587a9b58521a960a64095baa5b9a587a086a9b5957386726072753285718271976180317021a960a640a5b9a587a086a9b5738595739163867265726372607285327532 box21932_14_gram61_run32_eq (box21932_14_gram61_run64_eq))

def box21932_14_gram61 : Tree 12 := .close 69 0x659395baa5b9a587a9b58521a960a64095baa5b9a587a086a9b5957386726072753285718271976180317021a960a640a5b9a587a086a9b57385957391638672657263726072853275328132713282719761803185217021a960a587a0867385807391639043867263726542714261427042853275328132827185318231403154217321532143213210
private theorem box21932_14_gram61_checked : box21932_14_gram61.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram61_run (by decide +kernel)

def box21932_14_gram59 : Tree 12 := .split 12 0xa04282719460a274a7436072764270428132827143214021 1 2 (92645266371138) box21932_14_gram60 box21932_14_gram61
private theorem box21932_14_gram59_checked : box21932_14_gram59.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram59_run box21932_14_gram59_left_eq box21932_14_gram59_right_eq box21932_14_gram60_checked box21932_14_gram61_checked

private def box21932_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram58_right.bind (run row21932Orientation.signs 11 0x94609043946060727642704281328271405154214321))).map Grid.toRows)
private def box21932_14_gram62_run0 : Option (Grid 12) := box21932_14_gram62_run0Rows.map Grid.ofRows
private theorem box21932_14_gram62_run0_eq : (box21932_14_gram58_right.bind (run row21932Orientation.signs 11 0x94609043946060727642704281328271405154214321)) = box21932_14_gram62_run0 := by decide +kernel

private theorem box21932_14_gram62_run : box21932_14_gram58_right.bind (run row21932Orientation.signs 11 0x94609043946060727642704281328271405154214321) = box21932_14_gram62_run0 :=
  box21932_14_gram62_run0_eq

private def box21932_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram62_run0 0 0 1 2 (92645266371138) false).map Grid.toRows)
private def box21932_14_gram62_left : Option (Grid 12) := box21932_14_gram62_leftRows.map Grid.ofRows
private theorem box21932_14_gram62_left_eq : splitChild? row21932Orientation.signs box21932_14_gram62_run0 0 0 1 2 (92645266371138) false = box21932_14_gram62_left := by decide +kernel

private def box21932_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram62_run0 0 0 1 2 (92645266371138) true).map Grid.toRows)
private def box21932_14_gram62_right : Option (Grid 12) := box21932_14_gram62_rightRows.map Grid.ofRows
private theorem box21932_14_gram62_right_eq : splitChild? row21932Orientation.signs box21932_14_gram62_run0 0 0 1 2 (92645266371138) true = box21932_14_gram62_right := by decide +kernel

private def box21932_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram62_left.bind (run row21932Orientation.signs 32 0xb6a0b690a640a0b9b0a9a086a9b58675b06586726572853282718021b690a94095baa5b9a587a086a9b58675b0659543904385327532813280328271a9609460a587a086b69573858675a7849543b0439043657260726542704285327532843281328032405185318231542173215321432150213210))).map Grid.toRows)
private def box21932_14_gram63_run0 : Option (Grid 12) := box21932_14_gram63_run0Rows.map Grid.ofRows
private theorem box21932_14_gram63_run0_eq : (box21932_14_gram62_left.bind (run row21932Orientation.signs 32 0xb6a0b690a640a0b9b0a9a086a9b58675b06586726572853282718021b690a94095baa5b9a587a086a9b58675b0659543904385327532813280328271a9609460a587a086b69573858675a7849543b0439043657260726542704285327532843281328032405185318231542173215321432150213210)) = box21932_14_gram63_run0 := by decide +kernel

private def box21932_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram63_run0.bind (run row21932Orientation.signs 27 0xb6a0b690a640a0b9b0a9a086a9b58675b06586726572853282718021b690a94095baa5b9a587a086a9b58675b0659543904385327532))).map Grid.toRows)
private def box21932_14_gram63_run32 : Option (Grid 12) := box21932_14_gram63_run32Rows.map Grid.ofRows
private theorem box21932_14_gram63_run32_eq : (box21932_14_gram63_run0.bind (run row21932Orientation.signs 27 0xb6a0b690a640a0b9b0a9a086a9b58675b06586726572853282718021b690a94095baa5b9a587a086a9b58675b0659543904385327532)) = box21932_14_gram63_run32 := by decide +kernel

private theorem box21932_14_gram63_run : box21932_14_gram62_left.bind (run row21932Orientation.signs 59 0xb6a0b690a640a0b9b0a9a086a9b58675b06586726572853282718021b690a94095baa5b9a587a086a9b58675b0659543904385327532813280328271a9609460a587a086b69573858675a7849543b0439043657260726542704285327532843281328032405185318231542173215321432150213210) = box21932_14_gram63_run32 :=
  run_from_eq row21932Orientation.signs 32 27 0xb6a0b690a640a0b9b0a9a086a9b58675b06586726572853282718021b690a94095baa5b9a587a086a9b58675b0659543904385327532813280328271a9609460a587a086b69573858675a7849543b0439043657260726542704285327532843281328032405185318231542173215321432150213210 box21932_14_gram63_run0_eq (box21932_14_gram63_run32_eq)

def box21932_14_gram63 : Tree 12 := .close 59 0xb6a0b690a640a0b9b0a9a086a9b58675b06586726572853282718021b690a94095baa5b9a587a086a9b58675b0659543904385327532813280328271a9609460a587a086b69573858675a7849543b0439043657260726542704285327532843281328032405185318231542173215321432150213210
private theorem box21932_14_gram63_checked : box21932_14_gram63.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram63_run (by decide +kernel)

private def box21932_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram62_right.bind (run row21932Orientation.signs 32 0xa096a9b5a05495739753976195baa5b9a587a9b573859573917391639543904363726172976285327532713282718521a96094609240a587a0867385a784807392439043867284726072614270428532753281328271405185318231542173215321432150213210))).map Grid.toRows)
private def box21932_14_gram64_run0 : Option (Grid 12) := box21932_14_gram64_run0Rows.map Grid.ofRows
private theorem box21932_14_gram64_run0_eq : (box21932_14_gram62_right.bind (run row21932Orientation.signs 32 0xa096a9b5a05495739753976195baa5b9a587a9b573859573917391639543904363726172976285327532713282718521a96094609240a587a0867385a784807392439043867284726072614270428532753281328271405185318231542173215321432150213210)) = box21932_14_gram64_run0 := by decide +kernel

private def box21932_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram64_run0.bind (run row21932Orientation.signs 20 0xa096a9b5a05495739753976195baa5b9a587a9b57385957391739163954390436372617297628532))).map Grid.toRows)
private def box21932_14_gram64_run32 : Option (Grid 12) := box21932_14_gram64_run32Rows.map Grid.ofRows
private theorem box21932_14_gram64_run32_eq : (box21932_14_gram64_run0.bind (run row21932Orientation.signs 20 0xa096a9b5a05495739753976195baa5b9a587a9b57385957391739163954390436372617297628532)) = box21932_14_gram64_run32 := by decide +kernel

private theorem box21932_14_gram64_run : box21932_14_gram62_right.bind (run row21932Orientation.signs 52 0xa096a9b5a05495739753976195baa5b9a587a9b573859573917391639543904363726172976285327532713282718521a96094609240a587a0867385a784807392439043867284726072614270428532753281328271405185318231542173215321432150213210) = box21932_14_gram64_run32 :=
  run_from_eq row21932Orientation.signs 32 20 0xa096a9b5a05495739753976195baa5b9a587a9b573859573917391639543904363726172976285327532713282718521a96094609240a587a0867385a784807392439043867284726072614270428532753281328271405185318231542173215321432150213210 box21932_14_gram64_run0_eq (box21932_14_gram64_run32_eq)

def box21932_14_gram64 : Tree 12 := .close 52 0xa096a9b5a05495739753976195baa5b9a587a9b573859573917391639543904363726172976285327532713282718521a96094609240a587a0867385a784807392439043867284726072614270428532753281328271405185318231542173215321432150213210
private theorem box21932_14_gram64_checked : box21932_14_gram64.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram64_run (by decide +kernel)

def box21932_14_gram62 : Tree 12 := .split 11 0x94609043946060727642704281328271405154214321 1 2 (92645266371138) box21932_14_gram63 box21932_14_gram64
private theorem box21932_14_gram62_checked : box21932_14_gram62.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram62_run box21932_14_gram62_left_eq box21932_14_gram62_right_eq box21932_14_gram63_checked box21932_14_gram64_checked

def box21932_14_gram58 : Tree 12 := .split 8 0x81328271617281327032823150213210 2 4 (-77110009097065) box21932_14_gram59 box21932_14_gram62
private theorem box21932_14_gram58_checked : box21932_14_gram58.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram58_run box21932_14_gram58_left_eq box21932_14_gram58_right_eq box21932_14_gram59_checked box21932_14_gram62_checked

private def box21932_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram57_right.bind (run row21932Orientation.signs 32 0x63a9a396a9b59573a3826372a34282719761321095baa5b9a587a287a286a9b57385957391638672637261726142853275328132713253718271976182318521732153214321a960a64021303210a587a0867385a784857382738073916386728472637261726072753281327132703253718271823170318521732153212130321073858273753281327132827185318231403173215321432121303210))).map Grid.toRows)
private def box21932_14_gram65_run0 : Option (Grid 12) := box21932_14_gram65_run0Rows.map Grid.ofRows
private theorem box21932_14_gram65_run0_eq : (box21932_14_gram57_right.bind (run row21932Orientation.signs 32 0x63a9a396a9b59573a3826372a34282719761321095baa5b9a587a287a286a9b57385957391638672637261726142853275328132713253718271976182318521732153214321a960a64021303210a587a0867385a784857382738073916386728472637261726072753281327132703253718271823170318521732153212130321073858273753281327132827185318231403173215321432121303210)) = box21932_14_gram65_run0 := by decide +kernel

private def box21932_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram65_run0.bind (run row21932Orientation.signs 32 0x63a9a396a9b59573a3826372a34282719761321095baa5b9a587a287a286a9b57385957391638672637261726142853275328132713253718271976182318521732153214321a960a64021303210a587a0867385a7848573827380739163))).map Grid.toRows)
private def box21932_14_gram65_run32 : Option (Grid 12) := box21932_14_gram65_run32Rows.map Grid.ofRows
private theorem box21932_14_gram65_run32_eq : (box21932_14_gram65_run0.bind (run row21932Orientation.signs 32 0x63a9a396a9b59573a3826372a34282719761321095baa5b9a587a287a286a9b57385957391638672637261726142853275328132713253718271976182318521732153214321a960a64021303210a587a0867385a7848573827380739163)) = box21932_14_gram65_run32 := by decide +kernel

private def box21932_14_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram65_run32.bind (run row21932Orientation.signs 15 0x63a9a396a9b59573a3826372a34282719761321095baa5b9a587a287a286))).map Grid.toRows)
private def box21932_14_gram65_run64 : Option (Grid 12) := box21932_14_gram65_run64Rows.map Grid.ofRows
private theorem box21932_14_gram65_run64_eq : (box21932_14_gram65_run32.bind (run row21932Orientation.signs 15 0x63a9a396a9b59573a3826372a34282719761321095baa5b9a587a287a286)) = box21932_14_gram65_run64 := by decide +kernel

private theorem box21932_14_gram65_run : box21932_14_gram57_right.bind (run row21932Orientation.signs 79 0x63a9a396a9b59573a3826372a34282719761321095baa5b9a587a287a286a9b57385957391638672637261726142853275328132713253718271976182318521732153214321a960a64021303210a587a0867385a784857382738073916386728472637261726072753281327132703253718271823170318521732153212130321073858273753281327132827185318231403173215321432121303210) = box21932_14_gram65_run64 :=
  run_from_eq row21932Orientation.signs 32 47 0x63a9a396a9b59573a3826372a34282719761321095baa5b9a587a287a286a9b57385957391638672637261726142853275328132713253718271976182318521732153214321a960a64021303210a587a0867385a784857382738073916386728472637261726072753281327132703253718271823170318521732153212130321073858273753281327132827185318231403173215321432121303210 box21932_14_gram65_run0_eq (run_from_eq row21932Orientation.signs 32 15 0x63a9a396a9b59573a3826372a34282719761321095baa5b9a587a287a286a9b57385957391638672637261726142853275328132713253718271976182318521732153214321a960a64021303210a587a0867385a7848573827380739163 box21932_14_gram65_run32_eq (box21932_14_gram65_run64_eq))

def box21932_14_gram65 : Tree 12 := .close 79 0x63a9a396a9b59573a3826372a34282719761321095baa5b9a587a287a286a9b57385957391638672637261726142853275328132713253718271976182318521732153214321a960a64021303210a587a0867385a784857382738073916386728472637261726072753281327132703253718271823170318521732153212130321073858273753281327132827185318231403173215321432121303210
private theorem box21932_14_gram65_checked : box21932_14_gram65.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram65_run (by decide +kernel)

def box21932_14_gram57 : Tree 12 := .split 9 0x976494608132827176428132827154314321 1 2 (97519823419594) box21932_14_gram58 box21932_14_gram65
private theorem box21932_14_gram57_checked : box21932_14_gram57.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram57_run box21932_14_gram57_left_eq box21932_14_gram57_right_eq box21932_14_gram58_checked box21932_14_gram65_checked

def box21932_14_gram49 : Tree 12 := .split 16 0x2130321081325371827182312130321043727132213032102130321021303210 2 4 (-86776338464736) box21932_14_gram50 box21932_14_gram57
theorem box21932_14_gram49_checked : box21932_14_gram49.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram49_run box21932_14_gram49_left_eq box21932_14_gram49_right_eq box21932_14_gram50_checked box21932_14_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
