module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

/-! # Gram checks for row 27679 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram52_left.bind (run row27679Orientation.signs 2 0x75415431))).map Grid.toRows)
private def box27679_8_gram53_run0 : Option (Grid 12) := box27679_8_gram53_run0Rows.map Grid.ofRows
private theorem box27679_8_gram53_run0_eq : (box27679_8_gram52_left.bind (run row27679Orientation.signs 2 0x75415431)) = box27679_8_gram53_run0 := by decide +kernel

private theorem box27679_8_gram53_run : box27679_8_gram52_left.bind (run row27679Orientation.signs 2 0x75415431) = box27679_8_gram53_run0 :=
  box27679_8_gram53_run0_eq

private def box27679_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram53_run0 0 0 1 7 (-118872208126417) false).map Grid.toRows)
private def box27679_8_gram53_left : Option (Grid 12) := box27679_8_gram53_leftRows.map Grid.ofRows
private theorem box27679_8_gram53_left_eq : splitChild? row27679Orientation.signs box27679_8_gram53_run0 0 0 1 7 (-118872208126417) false = box27679_8_gram53_left := by decide +kernel

private def box27679_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram53_run0 0 0 1 7 (-118872208126417) true).map Grid.toRows)
private def box27679_8_gram53_right : Option (Grid 12) := box27679_8_gram53_rightRows.map Grid.ofRows
private theorem box27679_8_gram53_right_eq : splitChild? row27679Orientation.signs box27679_8_gram53_run0 0 0 1 7 (-118872208126417) true = box27679_8_gram53_right := by decide +kernel

private def box27679_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram53_left.bind (run row27679Orientation.signs 13 0xa821213032105471213032109740213082713271754173417041))).map Grid.toRows)
private def box27679_8_gram54_run0 : Option (Grid 12) := box27679_8_gram54_run0Rows.map Grid.ofRows
private theorem box27679_8_gram54_run0_eq : (box27679_8_gram53_left.bind (run row27679Orientation.signs 13 0xa821213032105471213032109740213082713271754173417041)) = box27679_8_gram54_run0 := by decide +kernel

private theorem box27679_8_gram54_run : box27679_8_gram53_left.bind (run row27679Orientation.signs 13 0xa821213032105471213032109740213082713271754173417041) = box27679_8_gram54_run0 :=
  box27679_8_gram54_run0_eq

private def box27679_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram54_run0 0 0 3 4 (136965019073446) false).map Grid.toRows)
private def box27679_8_gram54_left : Option (Grid 12) := box27679_8_gram54_leftRows.map Grid.ofRows
private theorem box27679_8_gram54_left_eq : splitChild? row27679Orientation.signs box27679_8_gram54_run0 0 0 3 4 (136965019073446) false = box27679_8_gram54_left := by decide +kernel

private def box27679_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram54_run0 0 0 3 4 (136965019073446) true).map Grid.toRows)
private def box27679_8_gram54_right : Option (Grid 12) := box27679_8_gram54_rightRows.map Grid.ofRows
private theorem box27679_8_gram54_right_eq : splitChild? row27679Orientation.signs box27679_8_gram54_run0 0 0 3 4 (136965019073446) true = box27679_8_gram54_right := by decide +kernel

private def box27679_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram54_left.bind (run row27679Orientation.signs 16 0x75a3a387a37575a3a821a3212130a397a387a175756332717541734153415431))).map Grid.toRows)
private def box27679_8_gram55_run0 : Option (Grid 12) := box27679_8_gram55_run0Rows.map Grid.ofRows
private theorem box27679_8_gram55_run0_eq : (box27679_8_gram54_left.bind (run row27679Orientation.signs 16 0x75a3a387a37575a3a821a3212130a397a387a175756332717541734153415431)) = box27679_8_gram55_run0 := by decide +kernel

private theorem box27679_8_gram55_run : box27679_8_gram54_left.bind (run row27679Orientation.signs 16 0x75a3a387a37575a3a821a3212130a397a387a175756332717541734153415431) = box27679_8_gram55_run0 :=
  box27679_8_gram55_run0_eq

def box27679_8_gram55 : Tree 12 := .close 16 0x75a3a387a37575a3a821a3212130a397a387a175756332717541734153415431
private theorem box27679_8_gram55_checked : box27679_8_gram55.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram55_run (by decide +kernel)

private def box27679_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram54_right.bind (run row27679Orientation.signs 32 0xb097b7a5b0a4b054a05475a3a073a453b543b490a470a3b9b5a7b3a7b7a5a375b054a05475a3b793b083a453b543a97154715341a9b0a470a9409740b5a7b3a7a387b7a5a375a175b084a854a05475a3b793b083a073a453b543a47154717051534185a7b3a7a375a175a05475a3a387a375a354a471547153415041a8212130321075baa175b543a172547153412130321075baa397b793b54397402130b38480739143904380433271734170414031))).map Grid.toRows)
private def box27679_8_gram56_run0 : Option (Grid 12) := box27679_8_gram56_run0Rows.map Grid.ofRows
private theorem box27679_8_gram56_run0_eq : (box27679_8_gram54_right.bind (run row27679Orientation.signs 32 0xb097b7a5b0a4b054a05475a3a073a453b543b490a470a3b9b5a7b3a7b7a5a375b054a05475a3b793b083a453b543a97154715341a9b0a470a9409740b5a7b3a7a387b7a5a375a175b084a854a05475a3b793b083a073a453b543a47154717051534185a7b3a7a375a175a05475a3a387a375a354a471547153415041a8212130321075baa175b543a172547153412130321075baa397b793b54397402130b38480739143904380433271734170414031)) = box27679_8_gram56_run0 := by decide +kernel

private def box27679_8_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram56_run0.bind (run row27679Orientation.signs 32 0xb097b7a5b0a4b054a05475a3a073a453b543b490a470a3b9b5a7b3a7b7a5a375b054a05475a3b793b083a453b543a97154715341a9b0a470a9409740b5a7b3a7a387b7a5a375a175b084a854a05475a3b793b083a073a453b543a47154717051534185a7b3a7a375a175a05475a3a387))).map Grid.toRows)
private def box27679_8_gram56_run32 : Option (Grid 12) := box27679_8_gram56_run32Rows.map Grid.ofRows
private theorem box27679_8_gram56_run32_eq : (box27679_8_gram56_run0.bind (run row27679Orientation.signs 32 0xb097b7a5b0a4b054a05475a3a073a453b543b490a470a3b9b5a7b3a7b7a5a375b054a05475a3b793b083a453b543a97154715341a9b0a470a9409740b5a7b3a7a387b7a5a375a175b084a854a05475a3b793b083a073a453b543a47154717051534185a7b3a7a375a175a05475a3a387)) = box27679_8_gram56_run32 := by decide +kernel

private def box27679_8_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram56_run32.bind (run row27679Orientation.signs 24 0xb097b7a5b0a4b054a05475a3a073a453b543b490a470a3b9b5a7b3a7b7a5a375b054a05475a3b793b083a453b543a971))).map Grid.toRows)
private def box27679_8_gram56_run64 : Option (Grid 12) := box27679_8_gram56_run64Rows.map Grid.ofRows
private theorem box27679_8_gram56_run64_eq : (box27679_8_gram56_run32.bind (run row27679Orientation.signs 24 0xb097b7a5b0a4b054a05475a3a073a453b543b490a470a3b9b5a7b3a7b7a5a375b054a05475a3b793b083a453b543a971)) = box27679_8_gram56_run64 := by decide +kernel

private theorem box27679_8_gram56_run : box27679_8_gram54_right.bind (run row27679Orientation.signs 88 0xb097b7a5b0a4b054a05475a3a073a453b543b490a470a3b9b5a7b3a7b7a5a375b054a05475a3b793b083a453b543a97154715341a9b0a470a9409740b5a7b3a7a387b7a5a375a175b084a854a05475a3b793b083a073a453b543a47154717051534185a7b3a7a375a175a05475a3a387a375a354a471547153415041a8212130321075baa175b543a172547153412130321075baa397b793b54397402130b38480739143904380433271734170414031) = box27679_8_gram56_run64 :=
  run_from_eq row27679Orientation.signs 32 56 0xb097b7a5b0a4b054a05475a3a073a453b543b490a470a3b9b5a7b3a7b7a5a375b054a05475a3b793b083a453b543a97154715341a9b0a470a9409740b5a7b3a7a387b7a5a375a175b084a854a05475a3b793b083a073a453b543a47154717051534185a7b3a7a375a175a05475a3a387a375a354a471547153415041a8212130321075baa175b543a172547153412130321075baa397b793b54397402130b38480739143904380433271734170414031 box27679_8_gram56_run0_eq (run_from_eq row27679Orientation.signs 32 24 0xb097b7a5b0a4b054a05475a3a073a453b543b490a470a3b9b5a7b3a7b7a5a375b054a05475a3b793b083a453b543a97154715341a9b0a470a9409740b5a7b3a7a387b7a5a375a175b084a854a05475a3b793b083a073a453b543a47154717051534185a7b3a7a375a175a05475a3a387 box27679_8_gram56_run32_eq (box27679_8_gram56_run64_eq))

def box27679_8_gram56 : Tree 12 := .close 88 0xb097b7a5b0a4b054a05475a3a073a453b543b490a470a3b9b5a7b3a7b7a5a375b054a05475a3b793b083a453b543a97154715341a9b0a470a9409740b5a7b3a7a387b7a5a375a175b084a854a05475a3b793b083a073a453b543a47154717051534185a7b3a7a375a175a05475a3a387a375a354a471547153415041a8212130321075baa175b543a172547153412130321075baa397b793b54397402130b38480739143904380433271734170414031
private theorem box27679_8_gram56_checked : box27679_8_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram56_run (by decide +kernel)

def box27679_8_gram54 : Tree 12 := .split 13 0xa821213032105471213032109740213082713271754173417041 3 4 (136965019073446) box27679_8_gram55 box27679_8_gram56
private theorem box27679_8_gram54_checked : box27679_8_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram54_run box27679_8_gram54_left_eq box27679_8_gram54_right_eq box27679_8_gram55_checked box27679_8_gram56_checked

private theorem box27679_8_gram57_run : box27679_8_gram53_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram53_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram53_right

private def box27679_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram53_right 0 0 3 4 (136965019073446) false).map Grid.toRows)
private def box27679_8_gram57_left : Option (Grid 12) := box27679_8_gram57_leftRows.map Grid.ofRows
private theorem box27679_8_gram57_left_eq : splitChild? row27679Orientation.signs box27679_8_gram53_right 0 0 3 4 (136965019073446) false = box27679_8_gram57_left := by decide +kernel

private def box27679_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram53_right 0 0 3 4 (136965019073446) true).map Grid.toRows)
private def box27679_8_gram57_right : Option (Grid 12) := box27679_8_gram57_rightRows.map Grid.ofRows
private theorem box27679_8_gram57_right_eq : splitChild? row27679Orientation.signs box27679_8_gram53_right 0 0 3 4 (136965019073446) true = box27679_8_gram57_right := by decide +kernel

private def box27679_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram57_left.bind (run row27679Orientation.signs 29 0x21303210a897a397a38775635341974021303210a897709154719741984021303210217380737563914390438043327175417341704154314031))).map Grid.toRows)
private def box27679_8_gram58_run0 : Option (Grid 12) := box27679_8_gram58_run0Rows.map Grid.ofRows
private theorem box27679_8_gram58_run0_eq : (box27679_8_gram57_left.bind (run row27679Orientation.signs 29 0x21303210a897a397a38775635341974021303210a897709154719741984021303210217380737563914390438043327175417341704154314031)) = box27679_8_gram58_run0 := by decide +kernel

private theorem box27679_8_gram58_run : box27679_8_gram57_left.bind (run row27679Orientation.signs 29 0x21303210a897a397a38775635341974021303210a897709154719741984021303210217380737563914390438043327175417341704154314031) = box27679_8_gram58_run0 :=
  box27679_8_gram58_run0_eq

private def box27679_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram58_run0 0 0 1 7 (-109208090753585) false).map Grid.toRows)
private def box27679_8_gram58_left : Option (Grid 12) := box27679_8_gram58_leftRows.map Grid.ofRows
private theorem box27679_8_gram58_left_eq : splitChild? row27679Orientation.signs box27679_8_gram58_run0 0 0 1 7 (-109208090753585) false = box27679_8_gram58_left := by decide +kernel

private def box27679_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram58_run0 0 0 1 7 (-109208090753585) true).map Grid.toRows)
private def box27679_8_gram58_right : Option (Grid 12) := box27679_8_gram58_rightRows.map Grid.ofRows
private theorem box27679_8_gram58_right_eq : splitChild? row27679Orientation.signs box27679_8_gram58_run0 0 0 1 7 (-109208090753585) true = box27679_8_gram58_right := by decide +kernel

private def box27679_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram58_left.bind (run row27679Orientation.signs 23 0x53a7a38773a5a375a35475a3a453a47154715341a32121303210a397a387a17521737563a1325471327175417341))).map Grid.toRows)
private def box27679_8_gram59_run0 : Option (Grid 12) := box27679_8_gram59_run0Rows.map Grid.ofRows
private theorem box27679_8_gram59_run0_eq : (box27679_8_gram58_left.bind (run row27679Orientation.signs 23 0x53a7a38773a5a375a35475a3a453a47154715341a32121303210a397a387a17521737563a1325471327175417341)) = box27679_8_gram59_run0 := by decide +kernel

private theorem box27679_8_gram59_run : box27679_8_gram58_left.bind (run row27679Orientation.signs 23 0x53a7a38773a5a375a35475a3a453a47154715341a32121303210a397a387a17521737563a1325471327175417341) = box27679_8_gram59_run0 :=
  box27679_8_gram59_run0_eq

def box27679_8_gram59 : Tree 12 := .close 23 0x53a7a38773a5a375a35475a3a453a47154715341a32121303210a397a387a17521737563a1325471327175417341
private theorem box27679_8_gram59_checked : box27679_8_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram58_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram59_run (by decide +kernel)

private def box27679_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram58_right.bind (run row27679Orientation.signs 19 0x53a7a387a375a35475a3a471a821a321a17575a38273756353412130a397a387547132717341))).map Grid.toRows)
private def box27679_8_gram60_run0 : Option (Grid 12) := box27679_8_gram60_run0Rows.map Grid.ofRows
private theorem box27679_8_gram60_run0_eq : (box27679_8_gram58_right.bind (run row27679Orientation.signs 19 0x53a7a387a375a35475a3a471a821a321a17575a38273756353412130a397a387547132717341)) = box27679_8_gram60_run0 := by decide +kernel

private theorem box27679_8_gram60_run : box27679_8_gram58_right.bind (run row27679Orientation.signs 19 0x53a7a387a375a35475a3a471a821a321a17575a38273756353412130a397a387547132717341) = box27679_8_gram60_run0 :=
  box27679_8_gram60_run0_eq

def box27679_8_gram60 : Tree 12 := .close 19 0x53a7a387a375a35475a3a471a821a321a17575a38273756353412130a397a387547132717341
private theorem box27679_8_gram60_checked : box27679_8_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram60_run (by decide +kernel)

def box27679_8_gram58 : Tree 12 := .split 29 0x21303210a897a397a38775635341974021303210a897709154719741984021303210217380737563914390438043327175417341704154314031 1 7 (-109208090753585) box27679_8_gram59 box27679_8_gram60
private theorem box27679_8_gram58_checked : box27679_8_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram57_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram58_run box27679_8_gram58_left_eq box27679_8_gram58_right_eq box27679_8_gram59_checked box27679_8_gram60_checked

private def box27679_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram57_right.bind (run row27679Orientation.signs 7 0x7091974091439043804370414031))).map Grid.toRows)
private def box27679_8_gram61_run0 : Option (Grid 12) := box27679_8_gram61_run0Rows.map Grid.ofRows
private theorem box27679_8_gram61_run0_eq : (box27679_8_gram57_right.bind (run row27679Orientation.signs 7 0x7091974091439043804370414031)) = box27679_8_gram61_run0 := by decide +kernel

private theorem box27679_8_gram61_run : box27679_8_gram57_right.bind (run row27679Orientation.signs 7 0x7091974091439043804370414031) = box27679_8_gram61_run0 :=
  box27679_8_gram61_run0_eq

private def box27679_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram61_run0 0 0 1 7 (-109208090753585) false).map Grid.toRows)
private def box27679_8_gram61_left : Option (Grid 12) := box27679_8_gram61_leftRows.map Grid.ofRows
private theorem box27679_8_gram61_left_eq : splitChild? row27679Orientation.signs box27679_8_gram61_run0 0 0 1 7 (-109208090753585) false = box27679_8_gram61_left := by decide +kernel

private def box27679_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram61_run0 0 0 1 7 (-109208090753585) true).map Grid.toRows)
private def box27679_8_gram61_right : Option (Grid 12) := box27679_8_gram61_rightRows.map Grid.ofRows
private theorem box27679_8_gram61_right_eq : splitChild? row27679Orientation.signs box27679_8_gram61_run0 0 0 1 7 (-109208090753585) true = box27679_8_gram61_right := by decide +kernel

private def box27679_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram61_left.bind (run row27679Orientation.signs 25 0x73a553a7a387a854a35475a3a453a47154715341854085a7a17575a3a387a897a39754719840974080737563754173417041))).map Grid.toRows)
private def box27679_8_gram62_run0 : Option (Grid 12) := box27679_8_gram62_run0Rows.map Grid.ofRows
private theorem box27679_8_gram62_run0_eq : (box27679_8_gram61_left.bind (run row27679Orientation.signs 25 0x73a553a7a387a854a35475a3a453a47154715341854085a7a17575a3a387a897a39754719840974080737563754173417041)) = box27679_8_gram62_run0 := by decide +kernel

private theorem box27679_8_gram62_run : box27679_8_gram61_left.bind (run row27679Orientation.signs 25 0x73a553a7a387a854a35475a3a453a47154715341854085a7a17575a3a387a897a39754719840974080737563754173417041) = box27679_8_gram62_run0 :=
  box27679_8_gram62_run0_eq

def box27679_8_gram62 : Tree 12 := .close 25 0x73a553a7a387a854a35475a3a453a47154715341854085a7a17575a3a387a897a39754719840974080737563754173417041
private theorem box27679_8_gram62_checked : box27679_8_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram61_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram62_run (by decide +kernel)

private def box27679_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram61_right.bind (run row27679Orientation.signs 18 0x547175a35341547175a3a387a897a3977563534132709840974080735471974173417041))).map Grid.toRows)
private def box27679_8_gram63_run0 : Option (Grid 12) := box27679_8_gram63_run0Rows.map Grid.ofRows
private theorem box27679_8_gram63_run0_eq : (box27679_8_gram61_right.bind (run row27679Orientation.signs 18 0x547175a35341547175a3a387a897a3977563534132709840974080735471974173417041)) = box27679_8_gram63_run0 := by decide +kernel

private theorem box27679_8_gram63_run : box27679_8_gram61_right.bind (run row27679Orientation.signs 18 0x547175a35341547175a3a387a897a3977563534132709840974080735471974173417041) = box27679_8_gram63_run0 :=
  box27679_8_gram63_run0_eq

private def box27679_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram63_run0 0 0 3 4 (141975575303979) false).map Grid.toRows)
private def box27679_8_gram63_left : Option (Grid 12) := box27679_8_gram63_leftRows.map Grid.ofRows
private theorem box27679_8_gram63_left_eq : splitChild? row27679Orientation.signs box27679_8_gram63_run0 0 0 3 4 (141975575303979) false = box27679_8_gram63_left := by decide +kernel

private def box27679_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram63_run0 0 0 3 4 (141975575303979) true).map Grid.toRows)
private def box27679_8_gram63_right : Option (Grid 12) := box27679_8_gram63_rightRows.map Grid.ofRows
private theorem box27679_8_gram63_right_eq : splitChild? row27679Orientation.signs box27679_8_gram63_run0 0 0 3 4 (141975575303979) true = box27679_8_gram63_right := by decide +kernel

private def box27679_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram63_left.bind (run row27679Orientation.signs 32 0xa781a871a8b9a9b8a187a175a85475a3819398738573a453a9719871a47184719741a32132708540213085a7a387a175a8b4a17475a381738073a453984391433271754173415341704154314031))).map Grid.toRows)
private def box27679_8_gram64_run0 : Option (Grid 12) := box27679_8_gram64_run0Rows.map Grid.ofRows
private theorem box27679_8_gram64_run0_eq : (box27679_8_gram63_left.bind (run row27679Orientation.signs 32 0xa781a871a8b9a9b8a187a175a85475a3819398738573a453a9719871a47184719741a32132708540213085a7a387a175a8b4a17475a381738073a453984391433271754173415341704154314031)) = box27679_8_gram64_run0 := by decide +kernel

private def box27679_8_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram64_run0.bind (run row27679Orientation.signs 7 0xa781a871a8b9a9b8a187a175a854))).map Grid.toRows)
private def box27679_8_gram64_run32 : Option (Grid 12) := box27679_8_gram64_run32Rows.map Grid.ofRows
private theorem box27679_8_gram64_run32_eq : (box27679_8_gram64_run0.bind (run row27679Orientation.signs 7 0xa781a871a8b9a9b8a187a175a854)) = box27679_8_gram64_run32 := by decide +kernel

private theorem box27679_8_gram64_run : box27679_8_gram63_left.bind (run row27679Orientation.signs 39 0xa781a871a8b9a9b8a187a175a85475a3819398738573a453a9719871a47184719741a32132708540213085a7a387a175a8b4a17475a381738073a453984391433271754173415341704154314031) = box27679_8_gram64_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0xa781a871a8b9a9b8a187a175a85475a3819398738573a453a9719871a47184719741a32132708540213085a7a387a175a8b4a17475a381738073a453984391433271754173415341704154314031 box27679_8_gram64_run0_eq (box27679_8_gram64_run32_eq)

def box27679_8_gram64 : Tree 12 := .close 39 0xa781a871a8b9a9b8a187a175a85475a3819398738573a453a9719871a47184719741a32132708540213085a7a387a175a8b4a17475a381738073a453984391433271754173415341704154314031
private theorem box27679_8_gram64_checked : box27679_8_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram63_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram64_run (by decide +kernel)

private def box27679_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram63_right.bind (run row27679Orientation.signs 32 0xb3a9a9b8b3a8b3a7b397b7a573a5a975a875a375b58475a38573a87195715471a371b790b49085a753a7a387a175b084a35475a3a4718471a85185a7a397a387a187a895a175a17475a38193a97398739571984097408540843085a7a3878073a4539843914390438043734170414031))).map Grid.toRows)
private def box27679_8_gram65_run0 : Option (Grid 12) := box27679_8_gram65_run0Rows.map Grid.ofRows
private theorem box27679_8_gram65_run0_eq : (box27679_8_gram63_right.bind (run row27679Orientation.signs 32 0xb3a9a9b8b3a8b3a7b397b7a573a5a975a875a375b58475a38573a87195715471a371b790b49085a753a7a387a175b084a35475a3a4718471a85185a7a397a387a187a895a175a17475a38193a97398739571984097408540843085a7a3878073a4539843914390438043734170414031)) = box27679_8_gram65_run0 := by decide +kernel

private def box27679_8_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram65_run0.bind (run row27679Orientation.signs 24 0xb3a9a9b8b3a8b3a7b397b7a573a5a975a875a375b58475a38573a87195715471a371b790b49085a753a7a387a175b084))).map Grid.toRows)
private def box27679_8_gram65_run32 : Option (Grid 12) := box27679_8_gram65_run32Rows.map Grid.ofRows
private theorem box27679_8_gram65_run32_eq : (box27679_8_gram65_run0.bind (run row27679Orientation.signs 24 0xb3a9a9b8b3a8b3a7b397b7a573a5a975a875a375b58475a38573a87195715471a371b790b49085a753a7a387a175b084)) = box27679_8_gram65_run32 := by decide +kernel

private theorem box27679_8_gram65_run : box27679_8_gram63_right.bind (run row27679Orientation.signs 56 0xb3a9a9b8b3a8b3a7b397b7a573a5a975a875a375b58475a38573a87195715471a371b790b49085a753a7a387a175b084a35475a3a4718471a85185a7a397a387a187a895a175a17475a38193a97398739571984097408540843085a7a3878073a4539843914390438043734170414031) = box27679_8_gram65_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0xb3a9a9b8b3a8b3a7b397b7a573a5a975a875a375b58475a38573a87195715471a371b790b49085a753a7a387a175b084a35475a3a4718471a85185a7a397a387a187a895a175a17475a38193a97398739571984097408540843085a7a3878073a4539843914390438043734170414031 box27679_8_gram65_run0_eq (box27679_8_gram65_run32_eq)

def box27679_8_gram65 : Tree 12 := .close 56 0xb3a9a9b8b3a8b3a7b397b7a573a5a975a875a375b58475a38573a87195715471a371b790b49085a753a7a387a175b084a35475a3a4718471a85185a7a397a387a187a895a175a17475a38193a97398739571984097408540843085a7a3878073a4539843914390438043734170414031
private theorem box27679_8_gram65_checked : box27679_8_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram65_run (by decide +kernel)

def box27679_8_gram63 : Tree 12 := .split 18 0x547175a35341547175a3a387a897a3977563534132709840974080735471974173417041 3 4 (141975575303979) box27679_8_gram64 box27679_8_gram65
private theorem box27679_8_gram63_checked : box27679_8_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram61_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram63_run box27679_8_gram63_left_eq box27679_8_gram63_right_eq box27679_8_gram64_checked box27679_8_gram65_checked

def box27679_8_gram61 : Tree 12 := .split 7 0x7091974091439043804370414031 1 7 (-109208090753585) box27679_8_gram62 box27679_8_gram63
private theorem box27679_8_gram61_checked : box27679_8_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram57_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram61_run box27679_8_gram61_left_eq box27679_8_gram61_right_eq box27679_8_gram62_checked box27679_8_gram63_checked

def box27679_8_gram57 : Tree 12 := .split 0 0x0 3 4 (136965019073446) box27679_8_gram58 box27679_8_gram61
private theorem box27679_8_gram57_checked : box27679_8_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram53_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram57_run box27679_8_gram57_left_eq box27679_8_gram57_right_eq box27679_8_gram58_checked box27679_8_gram61_checked

def box27679_8_gram53 : Tree 12 := .split 2 0x75415431 1 7 (-118872208126417) box27679_8_gram54 box27679_8_gram57
theorem box27679_8_gram53_checked : box27679_8_gram53.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram53_run box27679_8_gram53_left_eq box27679_8_gram53_right_eq box27679_8_gram54_checked box27679_8_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
