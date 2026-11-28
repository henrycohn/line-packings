module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.Bounds

/-! # Gram checks for row 21932 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram15_right.bind (run row21932Orientation.signs 21 0x823121303210753281327032827173212130321081328271823121303210213032102130321021303210))).map Grid.toRows)
private def box21932_13_gram47_run0 : Option (Grid 12) := box21932_13_gram47_run0Rows.map Grid.ofRows
private theorem box21932_13_gram47_run0_eq : (box21932_13_gram15_right.bind (run row21932Orientation.signs 21 0x823121303210753281327032827173212130321081328271823121303210213032102130321021303210)) = box21932_13_gram47_run0 := by decide +kernel

private theorem box21932_13_gram47_run : box21932_13_gram15_right.bind (run row21932Orientation.signs 21 0x823121303210753281327032827173212130321081328271823121303210213032102130321021303210) = box21932_13_gram47_run0 :=
  box21932_13_gram47_run0_eq

private def box21932_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram47_run0 0 0 2 4 (-86676697768829) false).map Grid.toRows)
private def box21932_13_gram47_left : Option (Grid 12) := box21932_13_gram47_leftRows.map Grid.ofRows
private theorem box21932_13_gram47_left_eq : splitChild? row21932Orientation.signs box21932_13_gram47_run0 0 0 2 4 (-86676697768829) false = box21932_13_gram47_left := by decide +kernel

private def box21932_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram47_run0 0 0 2 4 (-86676697768829) true).map Grid.toRows)
private def box21932_13_gram47_right : Option (Grid 12) := box21932_13_gram47_rightRows.map Grid.ofRows
private theorem box21932_13_gram47_right_eq : splitChild? row21932Orientation.signs box21932_13_gram47_run0 0 0 2 4 (-86676697768829) true = box21932_13_gram47_right := by decide +kernel

private def box21932_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram47_left.bind (run row21932Orientation.signs 2 0xa7434321))).map Grid.toRows)
private def box21932_13_gram48_run0 : Option (Grid 12) := box21932_13_gram48_run0Rows.map Grid.ofRows
private theorem box21932_13_gram48_run0_eq : (box21932_13_gram47_left.bind (run row21932Orientation.signs 2 0xa7434321)) = box21932_13_gram48_run0 := by decide +kernel

private theorem box21932_13_gram48_run : box21932_13_gram47_left.bind (run row21932Orientation.signs 2 0xa7434321) = box21932_13_gram48_run0 :=
  box21932_13_gram48_run0_eq

private def box21932_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram48_run0 0 0 2 4 (-96509098713246) false).map Grid.toRows)
private def box21932_13_gram48_left : Option (Grid 12) := box21932_13_gram48_leftRows.map Grid.ofRows
private theorem box21932_13_gram48_left_eq : splitChild? row21932Orientation.signs box21932_13_gram48_run0 0 0 2 4 (-96509098713246) false = box21932_13_gram48_left := by decide +kernel

private def box21932_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram48_run0 0 0 2 4 (-96509098713246) true).map Grid.toRows)
private def box21932_13_gram48_right : Option (Grid 12) := box21932_13_gram48_rightRows.map Grid.ofRows
private theorem box21932_13_gram48_right_eq : splitChild? row21932Orientation.signs box21932_13_gram48_run0 0 0 2 4 (-96509098713246) true = box21932_13_gram48_right := by decide +kernel

private def box21932_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram48_left.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b59573a96095baa9b597649573a0439762957153714031a96097609460921071a49143a04343a2607297627042a732a532a132403194609260a24343a26072a342a142a04270424031a674a274a2436372437276424321))).map Grid.toRows)
private def box21932_13_gram49_run0 : Option (Grid 12) := box21932_13_gram49_run0Rows.map Grid.ofRows
private theorem box21932_13_gram49_run0_eq : (box21932_13_gram48_left.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b59573a96095baa9b597649573a0439762957153714031a96097609460921071a49143a04343a2607297627042a732a532a132403194609260a24343a26072a342a142a04270424031a674a274a2436372437276424321)) = box21932_13_gram49_run0 := by decide +kernel

private def box21932_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram49_run0.bind (run row21932Orientation.signs 25 0xa396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b59573a96095baa9b597649573a0439762957153714031))).map Grid.toRows)
private def box21932_13_gram49_run32 : Option (Grid 12) := box21932_13_gram49_run32Rows.map Grid.ofRows
private theorem box21932_13_gram49_run32_eq : (box21932_13_gram49_run0.bind (run row21932Orientation.signs 25 0xa396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b59573a96095baa9b597649573a0439762957153714031)) = box21932_13_gram49_run32 := by decide +kernel

private theorem box21932_13_gram49_run : box21932_13_gram48_left.bind (run row21932Orientation.signs 57 0xa396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b59573a96095baa9b597649573a0439762957153714031a96097609460921071a49143a04343a2607297627042a732a532a132403194609260a24343a26072a342a142a04270424031a674a274a2436372437276424321) = box21932_13_gram49_run32 :=
  run_from_eq row21932Orientation.signs 32 25 0xa396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b59573a96095baa9b597649573a0439762957153714031a96097609460921071a49143a04343a2607297627042a732a532a132403194609260a24343a26072a342a142a04270424031a674a274a2436372437276424321 box21932_13_gram49_run0_eq (box21932_13_gram49_run32_eq)

def box21932_13_gram49 : Tree 12 := .close 57 0xa396a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b59573a96095baa9b597649573a0439762957153714031a96097609460921071a49143a04343a2607297627042a732a532a132403194609260a24343a26072a342a142a04270424031a674a274a2436372437276424321
private theorem box21932_13_gram49_checked : box21932_13_gram49.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram49_run (by decide +kernel)

private def box21932_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram48_right.bind (run row21932Orientation.signs 10 0x976097646072704240319460a674a27443727642))).map Grid.toRows)
private def box21932_13_gram50_run0 : Option (Grid 12) := box21932_13_gram50_run0Rows.map Grid.ofRows
private theorem box21932_13_gram50_run0_eq : (box21932_13_gram48_right.bind (run row21932Orientation.signs 10 0x976097646072704240319460a674a27443727642)) = box21932_13_gram50_run0 := by decide +kernel

private theorem box21932_13_gram50_run : box21932_13_gram48_right.bind (run row21932Orientation.signs 10 0x976097646072704240319460a674a27443727642) = box21932_13_gram50_run0 :=
  box21932_13_gram50_run0_eq

private def box21932_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram50_run0 0 0 1 2 (96742472096119) false).map Grid.toRows)
private def box21932_13_gram50_left : Option (Grid 12) := box21932_13_gram50_leftRows.map Grid.ofRows
private theorem box21932_13_gram50_left_eq : splitChild? row21932Orientation.signs box21932_13_gram50_run0 0 0 1 2 (96742472096119) false = box21932_13_gram50_left := by decide +kernel

private def box21932_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram50_run0 0 0 1 2 (96742472096119) true).map Grid.toRows)
private def box21932_13_gram50_right : Option (Grid 12) := box21932_13_gram50_rightRows.map Grid.ofRows
private theorem box21932_13_gram50_right_eq : splitChild? row21932Orientation.signs box21932_13_gram50_run0 0 0 1 2 (96742472096119) true = box21932_13_gram50_right := by decide +kernel

private def box21932_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram50_left.bind (run row21932Orientation.signs 12 0x813282718132827161727532813271328231732153213210))).map Grid.toRows)
private def box21932_13_gram51_run0 : Option (Grid 12) := box21932_13_gram51_run0Rows.map Grid.ofRows
private theorem box21932_13_gram51_run0_eq : (box21932_13_gram50_left.bind (run row21932Orientation.signs 12 0x813282718132827161727532813271328231732153213210)) = box21932_13_gram51_run0 := by decide +kernel

private theorem box21932_13_gram51_run : box21932_13_gram50_left.bind (run row21932Orientation.signs 12 0x813282718132827161727532813271328231732153213210) = box21932_13_gram51_run0 :=
  box21932_13_gram51_run0_eq

private def box21932_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram51_run0 0 0 2 4 (-91592898241038) false).map Grid.toRows)
private def box21932_13_gram51_left : Option (Grid 12) := box21932_13_gram51_leftRows.map Grid.ofRows
private theorem box21932_13_gram51_left_eq : splitChild? row21932Orientation.signs box21932_13_gram51_run0 0 0 2 4 (-91592898241038) false = box21932_13_gram51_left := by decide +kernel

private def box21932_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram51_run0 0 0 2 4 (-91592898241038) true).map Grid.toRows)
private def box21932_13_gram51_right : Option (Grid 12) := box21932_13_gram51_rightRows.map Grid.ofRows
private theorem box21932_13_gram51_right_eq : splitChild? row21932Orientation.signs box21932_13_gram51_run0 0 0 2 4 (-91592898241038) true = box21932_13_gram51_right := by decide +kernel

private def box21932_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram51_left.bind (run row21932Orientation.signs 26 0xa9b59573975395baa5b9a9b59573a5329761a960a086a674a2749163a2438672637260727642a34271426142a042704280324321))).map Grid.toRows)
private def box21932_13_gram52_run0 : Option (Grid 12) := box21932_13_gram52_run0Rows.map Grid.ofRows
private theorem box21932_13_gram52_run0_eq : (box21932_13_gram51_left.bind (run row21932Orientation.signs 26 0xa9b59573975395baa5b9a9b59573a5329761a960a086a674a2749163a2438672637260727642a34271426142a042704280324321)) = box21932_13_gram52_run0 := by decide +kernel

private theorem box21932_13_gram52_run : box21932_13_gram51_left.bind (run row21932Orientation.signs 26 0xa9b59573975395baa5b9a9b59573a5329761a960a086a674a2749163a2438672637260727642a34271426142a042704280324321) = box21932_13_gram52_run0 :=
  box21932_13_gram52_run0_eq

def box21932_13_gram52 : Tree 12 := .close 26 0xa9b59573975395baa5b9a9b59573a5329761a960a086a674a2749163a2438672637260727642a34271426142a042704280324321
private theorem box21932_13_gram52_checked : box21932_13_gram52.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram52_run (by decide +kernel)

private def box21932_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram51_right.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b5a532a96095baa5b9a086a9b59573a342a042a532867195719761a960a086a674a2749163a2438672637260727642a34271426142a04270428032827140314321))).map Grid.toRows)
private def box21932_13_gram53_run0 : Option (Grid 12) := box21932_13_gram53_run0Rows.map Grid.ofRows
private theorem box21932_13_gram53_run0_eq : (box21932_13_gram51_right.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b5a532a96095baa5b9a086a9b59573a342a042a532867195719761a960a086a674a2749163a2438672637260727642a34271426142a04270428032827140314321)) = box21932_13_gram53_run0 := by decide +kernel

private def box21932_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram53_run0.bind (run row21932Orientation.signs 5 0xa396a9b595baa5b9a9b5))).map Grid.toRows)
private def box21932_13_gram53_run32 : Option (Grid 12) := box21932_13_gram53_run32Rows.map Grid.ofRows
private theorem box21932_13_gram53_run32_eq : (box21932_13_gram53_run0.bind (run row21932Orientation.signs 5 0xa396a9b595baa5b9a9b5)) = box21932_13_gram53_run32 := by decide +kernel

private theorem box21932_13_gram53_run : box21932_13_gram51_right.bind (run row21932Orientation.signs 37 0xa396a9b595baa5b9a9b5a532a96095baa5b9a086a9b59573a342a042a532867195719761a960a086a674a2749163a2438672637260727642a34271426142a04270428032827140314321) = box21932_13_gram53_run32 :=
  run_from_eq row21932Orientation.signs 32 5 0xa396a9b595baa5b9a9b5a532a96095baa5b9a086a9b59573a342a042a532867195719761a960a086a674a2749163a2438672637260727642a34271426142a04270428032827140314321 box21932_13_gram53_run0_eq (box21932_13_gram53_run32_eq)

def box21932_13_gram53 : Tree 12 := .close 37 0xa396a9b595baa5b9a9b5a532a96095baa5b9a086a9b59573a342a042a532867195719761a960a086a674a2749163a2438672637260727642a34271426142a04270428032827140314321
private theorem box21932_13_gram53_checked : box21932_13_gram53.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram53_run (by decide +kernel)

def box21932_13_gram51 : Tree 12 := .split 12 0x813282718132827161727532813271328231732153213210 2 4 (-91592898241038) box21932_13_gram52 box21932_13_gram53
private theorem box21932_13_gram51_checked : box21932_13_gram51.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram51_run box21932_13_gram51_left_eq box21932_13_gram51_right_eq box21932_13_gram52_checked box21932_13_gram53_checked

private def box21932_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram50_right.bind (run row21932Orientation.signs 32 0xa5b9a9b59573a53275325371976173215321a9603210a5b9a086a9b57385a57395738073a9639163a743a24386726372437261726072a34261427042853275327132703282718231403173215321432121303210))).map Grid.toRows)
private def box21932_13_gram54_run0 : Option (Grid 12) := box21932_13_gram54_run0Rows.map Grid.ofRows
private theorem box21932_13_gram54_run0_eq : (box21932_13_gram50_right.bind (run row21932Orientation.signs 32 0xa5b9a9b59573a53275325371976173215321a9603210a5b9a086a9b57385a57395738073a9639163a743a24386726372437261726072a34261427042853275327132703282718231403173215321432121303210)) = box21932_13_gram54_run0 := by decide +kernel

private def box21932_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram54_run0.bind (run row21932Orientation.signs 10 0xa5b9a9b59573a53275325371976173215321a960))).map Grid.toRows)
private def box21932_13_gram54_run32 : Option (Grid 12) := box21932_13_gram54_run32Rows.map Grid.ofRows
private theorem box21932_13_gram54_run32_eq : (box21932_13_gram54_run0.bind (run row21932Orientation.signs 10 0xa5b9a9b59573a53275325371976173215321a960)) = box21932_13_gram54_run32 := by decide +kernel

private theorem box21932_13_gram54_run : box21932_13_gram50_right.bind (run row21932Orientation.signs 42 0xa5b9a9b59573a53275325371976173215321a9603210a5b9a086a9b57385a57395738073a9639163a743a24386726372437261726072a34261427042853275327132703282718231403173215321432121303210) = box21932_13_gram54_run32 :=
  run_from_eq row21932Orientation.signs 32 10 0xa5b9a9b59573a53275325371976173215321a9603210a5b9a086a9b57385a57395738073a9639163a743a24386726372437261726072a34261427042853275327132703282718231403173215321432121303210 box21932_13_gram54_run0_eq (box21932_13_gram54_run32_eq)

def box21932_13_gram54 : Tree 12 := .close 42 0xa5b9a9b59573a53275325371976173215321a9603210a5b9a086a9b57385a57395738073a9639163a743a24386726372437261726072a34261427042853275327132703282718231403173215321432121303210
private theorem box21932_13_gram54_checked : box21932_13_gram54.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram54_run (by decide +kernel)

def box21932_13_gram50 : Tree 12 := .split 10 0x976097646072704240319460a674a27443727642 1 2 (96742472096119) box21932_13_gram51 box21932_13_gram54
private theorem box21932_13_gram50_checked : box21932_13_gram50.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram50_run box21932_13_gram50_left_eq box21932_13_gram50_right_eq box21932_13_gram51_checked box21932_13_gram54_checked

def box21932_13_gram48 : Tree 12 := .split 2 0xa7434321 2 4 (-96509098713246) box21932_13_gram49 box21932_13_gram50
private theorem box21932_13_gram48_checked : box21932_13_gram48.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram48_run box21932_13_gram48_left_eq box21932_13_gram48_right_eq box21932_13_gram49_checked box21932_13_gram50_checked

private def box21932_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram47_right.bind (run row21932Orientation.signs 6 0x813282715432813282714321))).map Grid.toRows)
private def box21932_13_gram55_run0 : Option (Grid 12) := box21932_13_gram55_run0Rows.map Grid.ofRows
private theorem box21932_13_gram55_run0_eq : (box21932_13_gram47_right.bind (run row21932Orientation.signs 6 0x813282715432813282714321)) = box21932_13_gram55_run0 := by decide +kernel

private theorem box21932_13_gram55_run : box21932_13_gram47_right.bind (run row21932Orientation.signs 6 0x813282715432813282714321) = box21932_13_gram55_run0 :=
  box21932_13_gram55_run0_eq

private def box21932_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram55_run0 0 0 2 4 (-76844296824412) false).map Grid.toRows)
private def box21932_13_gram55_left : Option (Grid 12) := box21932_13_gram55_leftRows.map Grid.ofRows
private theorem box21932_13_gram55_left_eq : splitChild? row21932Orientation.signs box21932_13_gram55_run0 0 0 2 4 (-76844296824412) false = box21932_13_gram55_left := by decide +kernel

private def box21932_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram55_run0 0 0 2 4 (-76844296824412) true).map Grid.toRows)
private def box21932_13_gram55_right : Option (Grid 12) := box21932_13_gram55_rightRows.map Grid.ofRows
private theorem box21932_13_gram55_right_eq : splitChild? row21932Orientation.signs box21932_13_gram55_run0 0 0 2 4 (-76844296824412) true = box21932_13_gram55_right := by decide +kernel

private def box21932_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram55_left.bind (run row21932Orientation.signs 7 0x9764a0429460a274a74376424321))).map Grid.toRows)
private def box21932_13_gram56_run0 : Option (Grid 12) := box21932_13_gram56_run0Rows.map Grid.ofRows
private theorem box21932_13_gram56_run0_eq : (box21932_13_gram55_left.bind (run row21932Orientation.signs 7 0x9764a0429460a274a74376424321)) = box21932_13_gram56_run0 := by decide +kernel

private theorem box21932_13_gram56_run : box21932_13_gram55_left.bind (run row21932Orientation.signs 7 0x9764a0429460a274a74376424321) = box21932_13_gram56_run0 :=
  box21932_13_gram56_run0_eq

private def box21932_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram56_run0 0 0 1 2 (96742472096119) false).map Grid.toRows)
private def box21932_13_gram56_left : Option (Grid 12) := box21932_13_gram56_leftRows.map Grid.ofRows
private theorem box21932_13_gram56_left_eq : splitChild? row21932Orientation.signs box21932_13_gram56_run0 0 0 1 2 (96742472096119) false = box21932_13_gram56_left := by decide +kernel

private def box21932_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram56_run0 0 0 1 2 (96742472096119) true).map Grid.toRows)
private def box21932_13_gram56_right : Option (Grid 12) := box21932_13_gram56_rightRows.map Grid.ofRows
private theorem box21932_13_gram56_right_eq : splitChild? row21932Orientation.signs box21932_13_gram56_run0 0 0 1 2 (96742472096119) true = box21932_13_gram56_right := by decide +kernel

private def box21932_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram56_left.bind (run row21932Orientation.signs 9 0x813282716172813271328231732150213210))).map Grid.toRows)
private def box21932_13_gram57_run0 : Option (Grid 12) := box21932_13_gram57_run0Rows.map Grid.ofRows
private theorem box21932_13_gram57_run0_eq : (box21932_13_gram56_left.bind (run row21932Orientation.signs 9 0x813282716172813271328231732150213210)) = box21932_13_gram57_run0 := by decide +kernel

private theorem box21932_13_gram57_run : box21932_13_gram56_left.bind (run row21932Orientation.signs 9 0x813282716172813271328231732150213210) = box21932_13_gram57_run0 :=
  box21932_13_gram57_run0_eq

private def box21932_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram57_run0 0 0 2 4 (-81760497296621) false).map Grid.toRows)
private def box21932_13_gram57_left : Option (Grid 12) := box21932_13_gram57_leftRows.map Grid.ofRows
private theorem box21932_13_gram57_left_eq : splitChild? row21932Orientation.signs box21932_13_gram57_run0 0 0 2 4 (-81760497296621) false = box21932_13_gram57_left := by decide +kernel

private def box21932_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram57_run0 0 0 2 4 (-81760497296621) true).map Grid.toRows)
private def box21932_13_gram57_right : Option (Grid 12) := box21932_13_gram57_rightRows.map Grid.ofRows
private theorem box21932_13_gram57_right_eq : splitChild? row21932Orientation.signs box21932_13_gram57_run0 0 0 2 4 (-81760497296621) true = box21932_13_gram57_right := by decide +kernel

private def box21932_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram57_left.bind (run row21932Orientation.signs 27 0xa9609460a240a0869043a342a0428671827197619460a674a2749163a743867263726072764271426142704281328032827140314321))).map Grid.toRows)
private def box21932_13_gram58_run0 : Option (Grid 12) := box21932_13_gram58_run0Rows.map Grid.ofRows
private theorem box21932_13_gram58_run0_eq : (box21932_13_gram57_left.bind (run row21932Orientation.signs 27 0xa9609460a240a0869043a342a0428671827197619460a674a2749163a743867263726072764271426142704281328032827140314321)) = box21932_13_gram58_run0 := by decide +kernel

private theorem box21932_13_gram58_run : box21932_13_gram57_left.bind (run row21932Orientation.signs 27 0xa9609460a240a0869043a342a0428671827197619460a674a2749163a743867263726072764271426142704281328032827140314321) = box21932_13_gram58_run0 :=
  box21932_13_gram58_run0_eq

private def box21932_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram58_run0 0 0 1 2 (91833619357683) false).map Grid.toRows)
private def box21932_13_gram58_left : Option (Grid 12) := box21932_13_gram58_leftRows.map Grid.ofRows
private theorem box21932_13_gram58_left_eq : splitChild? row21932Orientation.signs box21932_13_gram58_run0 0 0 1 2 (91833619357683) false = box21932_13_gram58_left := by decide +kernel

private def box21932_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram58_run0 0 0 1 2 (91833619357683) true).map Grid.toRows)
private def box21932_13_gram58_right : Option (Grid 12) := box21932_13_gram58_rightRows.map Grid.ofRows
private theorem box21932_13_gram58_right_eq : splitChild? row21932Orientation.signs box21932_13_gram58_run0 0 0 1 2 (91833619357683) true = box21932_13_gram58_right := by decide +kernel

private def box21932_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram58_left.bind (run row21932Orientation.signs 32 0xa5b9a587a9b595438532753285718271a960946095baa5b9a587a086a9b595738073954390436072734271427042a53285327532813285318231542173215321432140213210))).map Grid.toRows)
private def box21932_13_gram59_run0 : Option (Grid 12) := box21932_13_gram59_run0Rows.map Grid.ofRows
private theorem box21932_13_gram59_run0_eq : (box21932_13_gram58_left.bind (run row21932Orientation.signs 32 0xa5b9a587a9b595438532753285718271a960946095baa5b9a587a086a9b595738073954390436072734271427042a53285327532813285318231542173215321432140213210)) = box21932_13_gram59_run0 := by decide +kernel

private def box21932_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram59_run0.bind (run row21932Orientation.signs 3 0xa5b9a587a9b5))).map Grid.toRows)
private def box21932_13_gram59_run32 : Option (Grid 12) := box21932_13_gram59_run32Rows.map Grid.ofRows
private theorem box21932_13_gram59_run32_eq : (box21932_13_gram59_run0.bind (run row21932Orientation.signs 3 0xa5b9a587a9b5)) = box21932_13_gram59_run32 := by decide +kernel

private theorem box21932_13_gram59_run : box21932_13_gram58_left.bind (run row21932Orientation.signs 35 0xa5b9a587a9b595438532753285718271a960946095baa5b9a587a086a9b595738073954390436072734271427042a53285327532813285318231542173215321432140213210) = box21932_13_gram59_run32 :=
  run_from_eq row21932Orientation.signs 32 3 0xa5b9a587a9b595438532753285718271a960946095baa5b9a587a086a9b595738073954390436072734271427042a53285327532813285318231542173215321432140213210 box21932_13_gram59_run0_eq (box21932_13_gram59_run32_eq)

def box21932_13_gram59 : Tree 12 := .close 35 0xa5b9a587a9b595438532753285718271a960946095baa5b9a587a086a9b595738073954390436072734271427042a53285327532813285318231542173215321432140213210
private theorem box21932_13_gram59_checked : box21932_13_gram59.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram59_run (by decide +kernel)

private def box21932_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram58_right.bind (run row21932Orientation.signs 23 0xa096a9b5a0549573976195baa5b9a587a9b5738595736142a5328532753282718531542173215321502140213210))).map Grid.toRows)
private def box21932_13_gram60_run0 : Option (Grid 12) := box21932_13_gram60_run0Rows.map Grid.ofRows
private theorem box21932_13_gram60_run0_eq : (box21932_13_gram58_right.bind (run row21932Orientation.signs 23 0xa096a9b5a0549573976195baa5b9a587a9b5738595736142a5328532753282718531542173215321502140213210)) = box21932_13_gram60_run0 := by decide +kernel

private theorem box21932_13_gram60_run : box21932_13_gram58_right.bind (run row21932Orientation.signs 23 0xa096a9b5a0549573976195baa5b9a587a9b5738595736142a5328532753282718531542173215321502140213210) = box21932_13_gram60_run0 :=
  box21932_13_gram60_run0_eq

def box21932_13_gram60 : Tree 12 := .close 23 0xa096a9b5a0549573976195baa5b9a587a9b5738595736142a5328532753282718531542173215321502140213210
private theorem box21932_13_gram60_checked : box21932_13_gram60.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram60_run (by decide +kernel)

def box21932_13_gram58 : Tree 12 := .split 27 0xa9609460a240a0869043a342a0428671827197619460a674a2749163a743867263726072764271426142704281328032827140314321 1 2 (91833619357683) box21932_13_gram59 box21932_13_gram60
private theorem box21932_13_gram58_checked : box21932_13_gram58.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram58_run box21932_13_gram58_left_eq box21932_13_gram58_right_eq box21932_13_gram59_checked box21932_13_gram60_checked

private def box21932_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram57_right.bind (run row21932Orientation.signs 27 0xa5878571b490a9609460a086b06590438671976194609163b04386726372607276426542714261427042813280328271403154214321))).map Grid.toRows)
private def box21932_13_gram61_run0 : Option (Grid 12) := box21932_13_gram61_run0Rows.map Grid.ofRows
private theorem box21932_13_gram61_run0_eq : (box21932_13_gram57_right.bind (run row21932Orientation.signs 27 0xa5878571b490a9609460a086b06590438671976194609163b04386726372607276426542714261427042813280328271403154214321)) = box21932_13_gram61_run0 := by decide +kernel

private theorem box21932_13_gram61_run : box21932_13_gram57_right.bind (run row21932Orientation.signs 27 0xa5878571b490a9609460a086b06590438671976194609163b04386726372607276426542714261427042813280328271403154214321) = box21932_13_gram61_run0 :=
  box21932_13_gram61_run0_eq

private def box21932_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram61_run0 0 0 1 2 (91833619357683) false).map Grid.toRows)
private def box21932_13_gram61_left : Option (Grid 12) := box21932_13_gram61_leftRows.map Grid.ofRows
private theorem box21932_13_gram61_left_eq : splitChild? row21932Orientation.signs box21932_13_gram61_run0 0 0 1 2 (91833619357683) false = box21932_13_gram61_left := by decide +kernel

private def box21932_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram61_run0 0 0 1 2 (91833619357683) true).map Grid.toRows)
private def box21932_13_gram61_right : Option (Grid 12) := box21932_13_gram61_rightRows.map Grid.ofRows
private theorem box21932_13_gram61_right_eq : splitChild? row21932Orientation.signs box21932_13_gram61_run0 0 0 1 2 (91833619357683) true = box21932_13_gram61_right := by decide +kernel

private def box21932_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram61_left.bind (run row21932Orientation.signs 32 0xb6a0b690a640a0b9b0a9a086a9b5b065a974a754a0549543904365729762753286719761b69094609240a5b9a587a9b5b054954392439143b0439043607265427342714261427042853275328132827185315421732153214321502140213210))).map Grid.toRows)
private def box21932_13_gram62_run0 : Option (Grid 12) := box21932_13_gram62_run0Rows.map Grid.ofRows
private theorem box21932_13_gram62_run0_eq : (box21932_13_gram61_left.bind (run row21932Orientation.signs 32 0xb6a0b690a640a0b9b0a9a086a9b5b065a974a754a0549543904365729762753286719761b69094609240a5b9a587a9b5b054954392439143b0439043607265427342714261427042853275328132827185315421732153214321502140213210)) = box21932_13_gram62_run0 := by decide +kernel

private def box21932_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram62_run0.bind (run row21932Orientation.signs 16 0xb6a0b690a640a0b9b0a9a086a9b5b065a974a754a05495439043657297627532))).map Grid.toRows)
private def box21932_13_gram62_run32 : Option (Grid 12) := box21932_13_gram62_run32Rows.map Grid.ofRows
private theorem box21932_13_gram62_run32_eq : (box21932_13_gram62_run0.bind (run row21932Orientation.signs 16 0xb6a0b690a640a0b9b0a9a086a9b5b065a974a754a05495439043657297627532)) = box21932_13_gram62_run32 := by decide +kernel

private theorem box21932_13_gram62_run : box21932_13_gram61_left.bind (run row21932Orientation.signs 48 0xb6a0b690a640a0b9b0a9a086a9b5b065a974a754a0549543904365729762753286719761b69094609240a5b9a587a9b5b054954392439143b0439043607265427342714261427042853275328132827185315421732153214321502140213210) = box21932_13_gram62_run32 :=
  run_from_eq row21932Orientation.signs 32 16 0xb6a0b690a640a0b9b0a9a086a9b5b065a974a754a0549543904365729762753286719761b69094609240a5b9a587a9b5b054954392439143b0439043607265427342714261427042853275328132827185315421732153214321502140213210 box21932_13_gram62_run0_eq (box21932_13_gram62_run32_eq)

def box21932_13_gram62 : Tree 12 := .close 48 0xb6a0b690a640a0b9b0a9a086a9b5b065a974a754a0549543904365729762753286719761b69094609240a5b9a587a9b5b054954392439143b0439043607265427342714261427042853275328132827185315421732153214321502140213210
private theorem box21932_13_gram62_checked : box21932_13_gram62.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram62_run (by decide +kernel)

private def box21932_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram61_right.bind (run row21932Orientation.signs 32 0xa5b9a587a9b595438532753282718521a960946095baa5b9a587a086a9b573858675a57495738073a7439543904365726072654273427042853275328132827185318231403154217321532143213210))).map Grid.toRows)
private def box21932_13_gram63_run0 : Option (Grid 12) := box21932_13_gram63_run0Rows.map Grid.ofRows
private theorem box21932_13_gram63_run0_eq : (box21932_13_gram61_right.bind (run row21932Orientation.signs 32 0xa5b9a587a9b595438532753282718521a960946095baa5b9a587a086a9b573858675a57495738073a7439543904365726072654273427042853275328132827185318231403154217321532143213210)) = box21932_13_gram63_run0 := by decide +kernel

private def box21932_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram63_run0.bind (run row21932Orientation.signs 8 0xa5b9a587a9b595438532753282718521))).map Grid.toRows)
private def box21932_13_gram63_run32 : Option (Grid 12) := box21932_13_gram63_run32Rows.map Grid.ofRows
private theorem box21932_13_gram63_run32_eq : (box21932_13_gram63_run0.bind (run row21932Orientation.signs 8 0xa5b9a587a9b595438532753282718521)) = box21932_13_gram63_run32 := by decide +kernel

private theorem box21932_13_gram63_run : box21932_13_gram61_right.bind (run row21932Orientation.signs 40 0xa5b9a587a9b595438532753282718521a960946095baa5b9a587a086a9b573858675a57495738073a7439543904365726072654273427042853275328132827185318231403154217321532143213210) = box21932_13_gram63_run32 :=
  run_from_eq row21932Orientation.signs 32 8 0xa5b9a587a9b595438532753282718521a960946095baa5b9a587a086a9b573858675a57495738073a7439543904365726072654273427042853275328132827185318231403154217321532143213210 box21932_13_gram63_run0_eq (box21932_13_gram63_run32_eq)

def box21932_13_gram63 : Tree 12 := .close 40 0xa5b9a587a9b595438532753282718521a960946095baa5b9a587a086a9b573858675a57495738073a7439543904365726072654273427042853275328132827185318231403154217321532143213210
private theorem box21932_13_gram63_checked : box21932_13_gram63.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram63_run (by decide +kernel)

def box21932_13_gram61 : Tree 12 := .split 27 0xa5878571b490a9609460a086b06590438671976194609163b04386726372607276426542714261427042813280328271403154214321 1 2 (91833619357683) box21932_13_gram62 box21932_13_gram63
private theorem box21932_13_gram61_checked : box21932_13_gram61.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram61_run box21932_13_gram61_left_eq box21932_13_gram61_right_eq box21932_13_gram62_checked box21932_13_gram63_checked

def box21932_13_gram57 : Tree 12 := .split 9 0x813282716172813271328231732150213210 2 4 (-81760497296621) box21932_13_gram58 box21932_13_gram61
private theorem box21932_13_gram57_checked : box21932_13_gram57.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram57_run box21932_13_gram57_left_eq box21932_13_gram57_right_eq box21932_13_gram58_checked box21932_13_gram61_checked

private def box21932_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram56_right.bind (run row21932Orientation.signs 32 0x937597659564659395739753945365726372437265427532537197615421732153214321321095baa5b9a587a9b573859573853275327132537182719761852173215321a960946021303210a5b9a587a086a9b573859573916386726372607261428532753281327132703253718271976182318521732153218021a96021303210a587a08673858573827380739163a7438672637261726072614270427532813271327032827185318231403173215321432121303210))).map Grid.toRows)
private def box21932_13_gram64_run0 : Option (Grid 12) := box21932_13_gram64_run0Rows.map Grid.ofRows
private theorem box21932_13_gram64_run0_eq : (box21932_13_gram56_right.bind (run row21932Orientation.signs 32 0x937597659564659395739753945365726372437265427532537197615421732153214321321095baa5b9a587a9b573859573853275327132537182719761852173215321a960946021303210a5b9a587a086a9b573859573916386726372607261428532753281327132703253718271976182318521732153218021a96021303210a587a08673858573827380739163a7438672637261726072614270427532813271327032827185318231403173215321432121303210)) = box21932_13_gram64_run0 := by decide +kernel

private def box21932_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram64_run0.bind (run row21932Orientation.signs 32 0x937597659564659395739753945365726372437265427532537197615421732153214321321095baa5b9a587a9b573859573853275327132537182719761852173215321a960946021303210a5b9a587a086a9b5738595739163867263726072614285327532813271327032537182719761823185217321))).map Grid.toRows)
private def box21932_13_gram64_run32 : Option (Grid 12) := box21932_13_gram64_run32Rows.map Grid.ofRows
private theorem box21932_13_gram64_run32_eq : (box21932_13_gram64_run0.bind (run row21932Orientation.signs 32 0x937597659564659395739753945365726372437265427532537197615421732153214321321095baa5b9a587a9b573859573853275327132537182719761852173215321a960946021303210a5b9a587a086a9b5738595739163867263726072614285327532813271327032537182719761823185217321)) = box21932_13_gram64_run32 := by decide +kernel

private def box21932_13_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram64_run32.bind (run row21932Orientation.signs 28 0x937597659564659395739753945365726372437265427532537197615421732153214321321095baa5b9a587a9b573859573853275327132))).map Grid.toRows)
private def box21932_13_gram64_run64 : Option (Grid 12) := box21932_13_gram64_run64Rows.map Grid.ofRows
private theorem box21932_13_gram64_run64_eq : (box21932_13_gram64_run32.bind (run row21932Orientation.signs 28 0x937597659564659395739753945365726372437265427532537197615421732153214321321095baa5b9a587a9b573859573853275327132)) = box21932_13_gram64_run64 := by decide +kernel

private theorem box21932_13_gram64_run : box21932_13_gram56_right.bind (run row21932Orientation.signs 92 0x937597659564659395739753945365726372437265427532537197615421732153214321321095baa5b9a587a9b573859573853275327132537182719761852173215321a960946021303210a5b9a587a086a9b573859573916386726372607261428532753281327132703253718271976182318521732153218021a96021303210a587a08673858573827380739163a7438672637261726072614270427532813271327032827185318231403173215321432121303210) = box21932_13_gram64_run64 :=
  run_from_eq row21932Orientation.signs 32 60 0x937597659564659395739753945365726372437265427532537197615421732153214321321095baa5b9a587a9b573859573853275327132537182719761852173215321a960946021303210a5b9a587a086a9b573859573916386726372607261428532753281327132703253718271976182318521732153218021a96021303210a587a08673858573827380739163a7438672637261726072614270427532813271327032827185318231403173215321432121303210 box21932_13_gram64_run0_eq (run_from_eq row21932Orientation.signs 32 28 0x937597659564659395739753945365726372437265427532537197615421732153214321321095baa5b9a587a9b573859573853275327132537182719761852173215321a960946021303210a5b9a587a086a9b5738595739163867263726072614285327532813271327032537182719761823185217321 box21932_13_gram64_run32_eq (box21932_13_gram64_run64_eq))

def box21932_13_gram64 : Tree 12 := .close 92 0x937597659564659395739753945365726372437265427532537197615421732153214321321095baa5b9a587a9b573859573853275327132537182719761852173215321a960946021303210a5b9a587a086a9b573859573916386726372607261428532753281327132703253718271976182318521732153218021a96021303210a587a08673858573827380739163a7438672637261726072614270427532813271327032827185318231403173215321432121303210
private theorem box21932_13_gram64_checked : box21932_13_gram64.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram64_run (by decide +kernel)

def box21932_13_gram56 : Tree 12 := .split 7 0x9764a0429460a274a74376424321 1 2 (96742472096119) box21932_13_gram57 box21932_13_gram64
private theorem box21932_13_gram56_checked : box21932_13_gram56.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram56_run box21932_13_gram56_left_eq box21932_13_gram56_right_eq box21932_13_gram57_checked box21932_13_gram64_checked

private def box21932_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram55_right.bind (run row21932Orientation.signs 6 0x946061726072764271427042))).map Grid.toRows)
private def box21932_13_gram65_run0 : Option (Grid 12) := box21932_13_gram65_run0Rows.map Grid.ofRows
private theorem box21932_13_gram65_run0_eq : (box21932_13_gram55_right.bind (run row21932Orientation.signs 6 0x946061726072764271427042)) = box21932_13_gram65_run0 := by decide +kernel

private theorem box21932_13_gram65_run : box21932_13_gram55_right.bind (run row21932Orientation.signs 6 0x946061726072764271427042) = box21932_13_gram65_run0 :=
  box21932_13_gram65_run0_eq

private def box21932_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram65_run0 0 0 1 2 (96742472096119) false).map Grid.toRows)
private def box21932_13_gram65_left : Option (Grid 12) := box21932_13_gram65_leftRows.map Grid.ofRows
private theorem box21932_13_gram65_left_eq : splitChild? row21932Orientation.signs box21932_13_gram65_run0 0 0 1 2 (96742472096119) false = box21932_13_gram65_left := by decide +kernel

private def box21932_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram65_run0 0 0 1 2 (96742472096119) true).map Grid.toRows)
private def box21932_13_gram65_right : Option (Grid 12) := box21932_13_gram65_rightRows.map Grid.ofRows
private theorem box21932_13_gram65_right_eq : splitChild? row21932Orientation.signs box21932_13_gram65_run0 0 0 1 2 (96742472096119) true = box21932_13_gram65_right := by decide +kernel

private def box21932_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram65_left.bind (run row21932Orientation.signs 4 0x7321532150213210))).map Grid.toRows)
private def box21932_13_gram66_run0 : Option (Grid 12) := box21932_13_gram66_run0Rows.map Grid.ofRows
private theorem box21932_13_gram66_run0_eq : (box21932_13_gram65_left.bind (run row21932Orientation.signs 4 0x7321532150213210)) = box21932_13_gram66_run0 := by decide +kernel

private theorem box21932_13_gram66_run : box21932_13_gram65_left.bind (run row21932Orientation.signs 4 0x7321532150213210) = box21932_13_gram66_run0 :=
  box21932_13_gram66_run0_eq

private def box21932_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram66_run0 0 0 2 4 (-71928096352204) false).map Grid.toRows)
private def box21932_13_gram66_left : Option (Grid 12) := box21932_13_gram66_leftRows.map Grid.ofRows
private theorem box21932_13_gram66_left_eq : splitChild? row21932Orientation.signs box21932_13_gram66_run0 0 0 2 4 (-71928096352204) false = box21932_13_gram66_left := by decide +kernel

private def box21932_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram66_run0 0 0 2 4 (-71928096352204) true).map Grid.toRows)
private def box21932_13_gram66_right : Option (Grid 12) := box21932_13_gram66_rightRows.map Grid.ofRows
private theorem box21932_13_gram66_right_eq : splitChild? row21932Orientation.signs box21932_13_gram66_run0 0 0 2 4 (-71928096352204) true = box21932_13_gram66_right := by decide +kernel

private def box21932_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram66_left.bind (run row21932Orientation.signs 31 0xa960a587a086a784813280328671857182718421813282719460849390437532813282719860946090438672607276427342714261427042405154214321))).map Grid.toRows)
private def box21932_13_gram67_run0 : Option (Grid 12) := box21932_13_gram67_run0Rows.map Grid.ofRows
private theorem box21932_13_gram67_run0_eq : (box21932_13_gram66_left.bind (run row21932Orientation.signs 31 0xa960a587a086a784813280328671857182718421813282719460849390437532813282719860946090438672607276427342714261427042405154214321)) = box21932_13_gram67_run0 := by decide +kernel

private theorem box21932_13_gram67_run : box21932_13_gram66_left.bind (run row21932Orientation.signs 31 0xa960a587a086a784813280328671857182718421813282719460849390437532813282719860946090438672607276427342714261427042405154214321) = box21932_13_gram67_run0 :=
  box21932_13_gram67_run0_eq

private def box21932_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram67_run0 0 0 1 2 (91833619357683) false).map Grid.toRows)
private def box21932_13_gram67_left : Option (Grid 12) := box21932_13_gram67_leftRows.map Grid.ofRows
private theorem box21932_13_gram67_left_eq : splitChild? row21932Orientation.signs box21932_13_gram67_run0 0 0 1 2 (91833619357683) false = box21932_13_gram67_left := by decide +kernel

private def box21932_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram67_run0 0 0 1 2 (91833619357683) true).map Grid.toRows)
private def box21932_13_gram67_right : Option (Grid 12) := box21932_13_gram67_rightRows.map Grid.ofRows
private theorem box21932_13_gram67_right_eq : splitChild? row21932Orientation.signs box21932_13_gram67_run0 0 0 1 2 (91833619357683) true = box21932_13_gram67_right := by decide +kernel

private def box21932_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram67_left.bind (run row21932Orientation.signs 25 0xa096a9b5a05495439043946095baa5b9a587a9b5954390436072704285327532827140518531542173215321432150213210))).map Grid.toRows)
private def box21932_13_gram68_run0 : Option (Grid 12) := box21932_13_gram68_run0Rows.map Grid.ofRows
private theorem box21932_13_gram68_run0_eq : (box21932_13_gram67_left.bind (run row21932Orientation.signs 25 0xa096a9b5a05495439043946095baa5b9a587a9b5954390436072704285327532827140518531542173215321432150213210)) = box21932_13_gram68_run0 := by decide +kernel

private theorem box21932_13_gram68_run : box21932_13_gram67_left.bind (run row21932Orientation.signs 25 0xa096a9b5a05495439043946095baa5b9a587a9b5954390436072704285327532827140518531542173215321432150213210) = box21932_13_gram68_run0 :=
  box21932_13_gram68_run0_eq

def box21932_13_gram68 : Tree 12 := .close 25 0xa096a9b5a05495439043946095baa5b9a587a9b5954390436072704285327532827140518531542173215321432150213210
private theorem box21932_13_gram68_checked : box21932_13_gram68.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram68_run (by decide +kernel)

private def box21932_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram67_right.bind (run row21932Orientation.signs 18 0xa096a9b5a05495baa5b9a587a9b595439043853275325421732153214321502140213210))).map Grid.toRows)
private def box21932_13_gram69_run0 : Option (Grid 12) := box21932_13_gram69_run0Rows.map Grid.ofRows
private theorem box21932_13_gram69_run0_eq : (box21932_13_gram67_right.bind (run row21932Orientation.signs 18 0xa096a9b5a05495baa5b9a587a9b595439043853275325421732153214321502140213210)) = box21932_13_gram69_run0 := by decide +kernel

private theorem box21932_13_gram69_run : box21932_13_gram67_right.bind (run row21932Orientation.signs 18 0xa096a9b5a05495baa5b9a587a9b595439043853275325421732153214321502140213210) = box21932_13_gram69_run0 :=
  box21932_13_gram69_run0_eq

def box21932_13_gram69 : Tree 12 := .close 18 0xa096a9b5a05495baa5b9a587a9b595439043853275325421732153214321502140213210
private theorem box21932_13_gram69_checked : box21932_13_gram69.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram69_run (by decide +kernel)

def box21932_13_gram67 : Tree 12 := .split 31 0xa960a587a086a784813280328671857182718421813282719460849390437532813282719860946090438672607276427342714261427042405154214321 1 2 (91833619357683) box21932_13_gram68 box21932_13_gram69
private theorem box21932_13_gram67_checked : box21932_13_gram67.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram67_run box21932_13_gram67_left_eq box21932_13_gram67_right_eq box21932_13_gram68_checked box21932_13_gram69_checked

private def box21932_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram66_right.bind (run row21932Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21932_13_gram70_run0 : Option (Grid 12) := box21932_13_gram70_run0Rows.map Grid.ofRows
private theorem box21932_13_gram70_run0_eq : (box21932_13_gram66_right.bind (run row21932Orientation.signs 1 0x7642)) = box21932_13_gram70_run0 := by decide +kernel

private theorem box21932_13_gram70_run : box21932_13_gram66_right.bind (run row21932Orientation.signs 1 0x7642) = box21932_13_gram70_run0 :=
  box21932_13_gram70_run0_eq

def box21932_13_gram70 : Tree 12 := .close 1 0x7642
private theorem box21932_13_gram70_checked : box21932_13_gram70.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram70_run (by decide +kernel)

def box21932_13_gram66 : Tree 12 := .split 4 0x7321532150213210 2 4 (-71928096352204) box21932_13_gram67 box21932_13_gram70
private theorem box21932_13_gram66_checked : box21932_13_gram66.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram66_run box21932_13_gram66_left_eq box21932_13_gram66_right_eq box21932_13_gram67_checked box21932_13_gram70_checked

private def box21932_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram65_right.bind (run row21932Orientation.signs 32 0xa396a9b5a674a75495736372a3427532537197615421321095baa5b9a587a287a9b5738595739173853275327132537182719761852173215321a96021303210a587a0867385a78485738273807391639043867263726072614270427532843281327132703282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_13_gram71_run0 : Option (Grid 12) := box21932_13_gram71_run0Rows.map Grid.ofRows
private theorem box21932_13_gram71_run0_eq : (box21932_13_gram65_right.bind (run row21932Orientation.signs 32 0xa396a9b5a674a75495736372a3427532537197615421321095baa5b9a587a287a9b5738595739173853275327132537182719761852173215321a96021303210a587a0867385a78485738273807391639043867263726072614270427532843281327132703282714051853182315421732153214321502121303210)) = box21932_13_gram71_run0 := by decide +kernel

private def box21932_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram71_run0.bind (run row21932Orientation.signs 30 0xa396a9b5a674a75495736372a3427532537197615421321095baa5b9a587a287a9b5738595739173853275327132537182719761852173215321a960))).map Grid.toRows)
private def box21932_13_gram71_run32 : Option (Grid 12) := box21932_13_gram71_run32Rows.map Grid.ofRows
private theorem box21932_13_gram71_run32_eq : (box21932_13_gram71_run0.bind (run row21932Orientation.signs 30 0xa396a9b5a674a75495736372a3427532537197615421321095baa5b9a587a287a9b5738595739173853275327132537182719761852173215321a960)) = box21932_13_gram71_run32 := by decide +kernel

private theorem box21932_13_gram71_run : box21932_13_gram65_right.bind (run row21932Orientation.signs 62 0xa396a9b5a674a75495736372a3427532537197615421321095baa5b9a587a287a9b5738595739173853275327132537182719761852173215321a96021303210a587a0867385a78485738273807391639043867263726072614270427532843281327132703282714051853182315421732153214321502121303210) = box21932_13_gram71_run32 :=
  run_from_eq row21932Orientation.signs 32 30 0xa396a9b5a674a75495736372a3427532537197615421321095baa5b9a587a287a9b5738595739173853275327132537182719761852173215321a96021303210a587a0867385a78485738273807391639043867263726072614270427532843281327132703282714051853182315421732153214321502121303210 box21932_13_gram71_run0_eq (box21932_13_gram71_run32_eq)

def box21932_13_gram71 : Tree 12 := .close 62 0xa396a9b5a674a75495736372a3427532537197615421321095baa5b9a587a287a9b5738595739173853275327132537182719761852173215321a96021303210a587a0867385a78485738273807391639043867263726072614270427532843281327132703282714051853182315421732153214321502121303210
private theorem box21932_13_gram71_checked : box21932_13_gram71.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram71_run (by decide +kernel)

def box21932_13_gram65 : Tree 12 := .split 6 0x946061726072764271427042 1 2 (96742472096119) box21932_13_gram66 box21932_13_gram71
private theorem box21932_13_gram65_checked : box21932_13_gram65.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram65_run box21932_13_gram65_left_eq box21932_13_gram65_right_eq box21932_13_gram66_checked box21932_13_gram71_checked

def box21932_13_gram55 : Tree 12 := .split 6 0x813282715432813282714321 2 4 (-76844296824412) box21932_13_gram56 box21932_13_gram65
private theorem box21932_13_gram55_checked : box21932_13_gram55.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram55_run box21932_13_gram55_left_eq box21932_13_gram55_right_eq box21932_13_gram56_checked box21932_13_gram65_checked

def box21932_13_gram47 : Tree 12 := .split 21 0x823121303210753281327032827173212130321081328271823121303210213032102130321021303210 2 4 (-86676697768829) box21932_13_gram48 box21932_13_gram55
theorem box21932_13_gram47_checked : box21932_13_gram47.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram47_run box21932_13_gram47_left_eq box21932_13_gram47_right_eq box21932_13_gram48_checked box21932_13_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
