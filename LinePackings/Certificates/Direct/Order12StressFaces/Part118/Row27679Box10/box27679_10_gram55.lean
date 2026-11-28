module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

/-! # Gram checks for row 27679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram54_left.bind (run row27679Orientation.signs 2 0x75415431))).map Grid.toRows)
private def box27679_10_gram55_run0 : Option (Grid 12) := box27679_10_gram55_run0Rows.map Grid.ofRows
private theorem box27679_10_gram55_run0_eq : (box27679_10_gram54_left.bind (run row27679Orientation.signs 2 0x75415431)) = box27679_10_gram55_run0 := by decide +kernel

private theorem box27679_10_gram55_run : box27679_10_gram54_left.bind (run row27679Orientation.signs 2 0x75415431) = box27679_10_gram55_run0 :=
  box27679_10_gram55_run0_eq

private def box27679_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram55_run0 0 0 1 7 (-117192987532039) false).map Grid.toRows)
private def box27679_10_gram55_left : Option (Grid 12) := box27679_10_gram55_leftRows.map Grid.ofRows
private theorem box27679_10_gram55_left_eq : splitChild? row27679Orientation.signs box27679_10_gram55_run0 0 0 1 7 (-117192987532039) false = box27679_10_gram55_left := by decide +kernel

private def box27679_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram55_run0 0 0 1 7 (-117192987532039) true).map Grid.toRows)
private def box27679_10_gram55_right : Option (Grid 12) := box27679_10_gram55_rightRows.map Grid.ofRows
private theorem box27679_10_gram55_right_eq : splitChild? row27679Orientation.signs box27679_10_gram55_run0 0 0 1 7 (-117192987532039) true = box27679_10_gram55_right := by decide +kernel

private def box27679_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram55_left.bind (run row27679Orientation.signs 6 0x547132102173827197417541))).map Grid.toRows)
private def box27679_10_gram56_run0 : Option (Grid 12) := box27679_10_gram56_run0Rows.map Grid.ofRows
private theorem box27679_10_gram56_run0_eq : (box27679_10_gram55_left.bind (run row27679Orientation.signs 6 0x547132102173827197417541)) = box27679_10_gram56_run0 := by decide +kernel

private theorem box27679_10_gram56_run : box27679_10_gram55_left.bind (run row27679Orientation.signs 6 0x547132102173827197417541) = box27679_10_gram56_run0 :=
  box27679_10_gram56_run0_eq

private def box27679_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram56_run0 0 0 3 4 (136740292008727) false).map Grid.toRows)
private def box27679_10_gram56_left : Option (Grid 12) := box27679_10_gram56_leftRows.map Grid.ofRows
private theorem box27679_10_gram56_left_eq : splitChild? row27679Orientation.signs box27679_10_gram56_run0 0 0 3 4 (136740292008727) false = box27679_10_gram56_left := by decide +kernel

private def box27679_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram56_run0 0 0 3 4 (136740292008727) true).map Grid.toRows)
private def box27679_10_gram56_right : Option (Grid 12) := box27679_10_gram56_rightRows.map Grid.ofRows
private theorem box27679_10_gram56_right_eq : splitChild? row27679Orientation.signs box27679_10_gram56_run0 0 0 3 4 (136740292008727) true = box27679_10_gram56_right := by decide +kernel

private def box27679_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram56_left.bind (run row27679Orientation.signs 22 0x53a7a38773a5a37575a3a8212130321053a7a387a354a471a8212130a397a175756332717541734153415431))).map Grid.toRows)
private def box27679_10_gram57_run0 : Option (Grid 12) := box27679_10_gram57_run0Rows.map Grid.ofRows
private theorem box27679_10_gram57_run0_eq : (box27679_10_gram56_left.bind (run row27679Orientation.signs 22 0x53a7a38773a5a37575a3a8212130321053a7a387a354a471a8212130a397a175756332717541734153415431)) = box27679_10_gram57_run0 := by decide +kernel

private theorem box27679_10_gram57_run : box27679_10_gram56_left.bind (run row27679Orientation.signs 22 0x53a7a38773a5a37575a3a8212130321053a7a387a354a471a8212130a397a175756332717541734153415431) = box27679_10_gram57_run0 :=
  box27679_10_gram57_run0_eq

def box27679_10_gram57 : Tree 12 := .close 22 0x53a7a38773a5a37575a3a8212130321053a7a387a354a471a8212130a397a175756332717541734153415431
private theorem box27679_10_gram57_checked : box27679_10_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram57_run (by decide +kernel)

private def box27679_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram56_right.bind (run row27679Orientation.signs 32 0x75baa175b543547175bab5435471534175bab543547153412130321075bab543a172547153412130321075bab543547153412130321075bab54354712130321075bab5435471534175bab79097402130a397b384b084b193b083b5439143904380433271734170414031))).map Grid.toRows)
private def box27679_10_gram58_run0 : Option (Grid 12) := box27679_10_gram58_run0Rows.map Grid.ofRows
private theorem box27679_10_gram58_run0_eq : (box27679_10_gram56_right.bind (run row27679Orientation.signs 32 0x75baa175b543547175bab5435471534175bab543547153412130321075bab543a172547153412130321075bab543547153412130321075bab54354712130321075bab5435471534175bab79097402130a397b384b084b193b083b5439143904380433271734170414031)) = box27679_10_gram58_run0 := by decide +kernel

private def box27679_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram58_run0.bind (run row27679Orientation.signs 21 0x75baa175b543547175bab5435471534175bab543547153412130321075bab543a1725471534121303210))).map Grid.toRows)
private def box27679_10_gram58_run32 : Option (Grid 12) := box27679_10_gram58_run32Rows.map Grid.ofRows
private theorem box27679_10_gram58_run32_eq : (box27679_10_gram58_run0.bind (run row27679Orientation.signs 21 0x75baa175b543547175bab5435471534175bab543547153412130321075bab543a1725471534121303210)) = box27679_10_gram58_run32 := by decide +kernel

private theorem box27679_10_gram58_run : box27679_10_gram56_right.bind (run row27679Orientation.signs 53 0x75baa175b543547175bab5435471534175bab543547153412130321075bab543a172547153412130321075bab543547153412130321075bab54354712130321075bab5435471534175bab79097402130a397b384b084b193b083b5439143904380433271734170414031) = box27679_10_gram58_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0x75baa175b543547175bab5435471534175bab543547153412130321075bab543a172547153412130321075bab543547153412130321075bab54354712130321075bab5435471534175bab79097402130a397b384b084b193b083b5439143904380433271734170414031 box27679_10_gram58_run0_eq (box27679_10_gram58_run32_eq)

private def box27679_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram58_run32 0 0 1 7 (-126471714398818) false).map Grid.toRows)
private def box27679_10_gram58_left : Option (Grid 12) := box27679_10_gram58_leftRows.map Grid.ofRows
private theorem box27679_10_gram58_left_eq : splitChild? row27679Orientation.signs box27679_10_gram58_run32 0 0 1 7 (-126471714398818) false = box27679_10_gram58_left := by decide +kernel

private def box27679_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram58_run32 0 0 1 7 (-126471714398818) true).map Grid.toRows)
private def box27679_10_gram58_right : Option (Grid 12) := box27679_10_gram58_rightRows.map Grid.ofRows
private theorem box27679_10_gram58_right_eq : splitChild? row27679Orientation.signs box27679_10_gram58_run32 0 0 1 7 (-126471714398818) true = box27679_10_gram58_right := by decide +kernel

private def box27679_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram58_left.bind (run row27679Orientation.signs 32 0xa9b2a2b192b1b2a1b291b281a97121303210b1a7b7a5a17575a3b793a973b54354719271a32197402130321075baa387a175b793b283217332719741754173417041a821))).map Grid.toRows)
private def box27679_10_gram59_run0 : Option (Grid 12) := box27679_10_gram59_run0Rows.map Grid.ofRows
private theorem box27679_10_gram59_run0_eq : (box27679_10_gram58_left.bind (run row27679Orientation.signs 32 0xa9b2a2b192b1b2a1b291b281a97121303210b1a7b7a5a17575a3b793a973b54354719271a32197402130321075baa387a175b793b283217332719741754173417041a821)) = box27679_10_gram59_run0 := by decide +kernel

private def box27679_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram59_run0.bind (run row27679Orientation.signs 2 0xa9b2a2b1))).map Grid.toRows)
private def box27679_10_gram59_run32 : Option (Grid 12) := box27679_10_gram59_run32Rows.map Grid.ofRows
private theorem box27679_10_gram59_run32_eq : (box27679_10_gram59_run0.bind (run row27679Orientation.signs 2 0xa9b2a2b1)) = box27679_10_gram59_run32 := by decide +kernel

private theorem box27679_10_gram59_run : box27679_10_gram58_left.bind (run row27679Orientation.signs 34 0xa9b2a2b192b1b2a1b291b281a97121303210b1a7b7a5a17575a3b793a973b54354719271a32197402130321075baa387a175b793b283217332719741754173417041a821) = box27679_10_gram59_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0xa9b2a2b192b1b2a1b291b281a97121303210b1a7b7a5a17575a3b793a973b54354719271a32197402130321075baa387a175b793b283217332719741754173417041a821 box27679_10_gram59_run0_eq (box27679_10_gram59_run32_eq)

def box27679_10_gram59 : Tree 12 := .close 34 0xa9b2a2b192b1b2a1b291b281a97121303210b1a7b7a5a17575a3b793a973b54354719271a32197402130321075baa387a175b793b283217332719741754173417041a821
private theorem box27679_10_gram59_checked : box27679_10_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram59_run (by decide +kernel)

private def box27679_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram58_right.bind (run row27679Orientation.signs 32 0x10a5a175a0b4b0a4a174a05475a3b083a073a4538053a4715471a051503185a7b3a753a7a387b7a5a375a175a174507475a3a453b5435471a821a3212130321053a7a387a175a174a35475a3b793a453a47154715341a821a3219740213075baa397a387a175b79382738073b5435471327173417041a821))).map Grid.toRows)
private def box27679_10_gram60_run0 : Option (Grid 12) := box27679_10_gram60_run0Rows.map Grid.ofRows
private theorem box27679_10_gram60_run0_eq : (box27679_10_gram58_right.bind (run row27679Orientation.signs 32 0x10a5a175a0b4b0a4a174a05475a3b083a073a4538053a4715471a051503185a7b3a753a7a387b7a5a375a175a174507475a3a453b5435471a821a3212130321053a7a387a175a174a35475a3b793a453a47154715341a821a3219740213075baa397a387a175b79382738073b5435471327173417041a821)) = box27679_10_gram60_run0 := by decide +kernel

private def box27679_10_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram60_run0.bind (run row27679Orientation.signs 28 0x10a5a175a0b4b0a4a174a05475a3b083a073a4538053a4715471a051503185a7b3a753a7a387b7a5a375a175a174507475a3a453b5435471))).map Grid.toRows)
private def box27679_10_gram60_run32 : Option (Grid 12) := box27679_10_gram60_run32Rows.map Grid.ofRows
private theorem box27679_10_gram60_run32_eq : (box27679_10_gram60_run0.bind (run row27679Orientation.signs 28 0x10a5a175a0b4b0a4a174a05475a3b083a073a4538053a4715471a051503185a7b3a753a7a387b7a5a375a175a174507475a3a453b5435471)) = box27679_10_gram60_run32 := by decide +kernel

private theorem box27679_10_gram60_run : box27679_10_gram58_right.bind (run row27679Orientation.signs 60 0x10a5a175a0b4b0a4a174a05475a3b083a073a4538053a4715471a051503185a7b3a753a7a387b7a5a375a175a174507475a3a453b5435471a821a3212130321053a7a387a175a174a35475a3b793a453a47154715341a821a3219740213075baa397a387a175b79382738073b5435471327173417041a821) = box27679_10_gram60_run32 :=
  run_from_eq row27679Orientation.signs 32 28 0x10a5a175a0b4b0a4a174a05475a3b083a073a4538053a4715471a051503185a7b3a753a7a387b7a5a375a175a174507475a3a453b5435471a821a3212130321053a7a387a175a174a35475a3b793a453a47154715341a821a3219740213075baa397a387a175b79382738073b5435471327173417041a821 box27679_10_gram60_run0_eq (box27679_10_gram60_run32_eq)

def box27679_10_gram60 : Tree 12 := .close 60 0x10a5a175a0b4b0a4a174a05475a3b083a073a4538053a4715471a051503185a7b3a753a7a387b7a5a375a175a174507475a3a453b5435471a821a3212130321053a7a387a175a174a35475a3b793a453a47154715341a821a3219740213075baa397a387a175b79382738073b5435471327173417041a821
private theorem box27679_10_gram60_checked : box27679_10_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram60_run (by decide +kernel)

def box27679_10_gram58 : Tree 12 := .split 53 0x75baa175b543547175bab5435471534175bab543547153412130321075bab543a172547153412130321075bab543547153412130321075bab54354712130321075bab5435471534175bab79097402130a397b384b084b193b083b5439143904380433271734170414031 1 7 (-126471714398818) box27679_10_gram59 box27679_10_gram60
private theorem box27679_10_gram58_checked : box27679_10_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram58_run box27679_10_gram58_left_eq box27679_10_gram58_right_eq box27679_10_gram59_checked box27679_10_gram60_checked

def box27679_10_gram56 : Tree 12 := .split 6 0x547132102173827197417541 3 4 (136740292008727) box27679_10_gram57 box27679_10_gram58
private theorem box27679_10_gram56_checked : box27679_10_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram56_run box27679_10_gram56_left_eq box27679_10_gram56_right_eq box27679_10_gram57_checked box27679_10_gram58_checked

private theorem box27679_10_gram61_run : box27679_10_gram55_right.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram55_right :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram55_right

private def box27679_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram55_right 0 0 3 4 (136740292008727) false).map Grid.toRows)
private def box27679_10_gram61_left : Option (Grid 12) := box27679_10_gram61_leftRows.map Grid.ofRows
private theorem box27679_10_gram61_left_eq : splitChild? row27679Orientation.signs box27679_10_gram55_right 0 0 3 4 (136740292008727) false = box27679_10_gram61_left := by decide +kernel

private def box27679_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram55_right 0 0 3 4 (136740292008727) true).map Grid.toRows)
private def box27679_10_gram61_right : Option (Grid 12) := box27679_10_gram61_rightRows.map Grid.ofRows
private theorem box27679_10_gram61_right_eq : splitChild? row27679Orientation.signs box27679_10_gram55_right 0 0 3 4 (136740292008727) true = box27679_10_gram61_right := by decide +kernel

private def box27679_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram61_left.bind (run row27679Orientation.signs 25 0x53413210547121303210a3877563534121303210a89754719741984021738073914390438043327175417341704154314031))).map Grid.toRows)
private def box27679_10_gram62_run0 : Option (Grid 12) := box27679_10_gram62_run0Rows.map Grid.ofRows
private theorem box27679_10_gram62_run0_eq : (box27679_10_gram61_left.bind (run row27679Orientation.signs 25 0x53413210547121303210a3877563534121303210a89754719741984021738073914390438043327175417341704154314031)) = box27679_10_gram62_run0 := by decide +kernel

private theorem box27679_10_gram62_run : box27679_10_gram61_left.bind (run row27679Orientation.signs 25 0x53413210547121303210a3877563534121303210a89754719741984021738073914390438043327175417341704154314031) = box27679_10_gram62_run0 :=
  box27679_10_gram62_run0_eq

private def box27679_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram62_run0 0 0 1 7 (-107914260665260) false).map Grid.toRows)
private def box27679_10_gram62_left : Option (Grid 12) := box27679_10_gram62_leftRows.map Grid.ofRows
private theorem box27679_10_gram62_left_eq : splitChild? row27679Orientation.signs box27679_10_gram62_run0 0 0 1 7 (-107914260665260) false = box27679_10_gram62_left := by decide +kernel

private def box27679_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram62_run0 0 0 1 7 (-107914260665260) true).map Grid.toRows)
private def box27679_10_gram62_right : Option (Grid 12) := box27679_10_gram62_rightRows.map Grid.ofRows
private theorem box27679_10_gram62_right_eq : splitChild? row27679Orientation.signs box27679_10_gram62_run0 0 0 1 7 (-107914260665260) true = box27679_10_gram62_right := by decide +kernel

private def box27679_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram62_left.bind (run row27679Orientation.signs 32 0xa175a17475a3a4535471a371a3212130321053a7a387a175a174a35475a3a453a47154715341a821a32121303210a397a387a175a47382732173756354718271327175417341))).map Grid.toRows)
private def box27679_10_gram63_run0 : Option (Grid 12) := box27679_10_gram63_run0Rows.map Grid.ofRows
private theorem box27679_10_gram63_run0_eq : (box27679_10_gram62_left.bind (run row27679Orientation.signs 32 0xa175a17475a3a4535471a371a3212130321053a7a387a175a174a35475a3a453a47154715341a821a32121303210a397a387a175a47382732173756354718271327175417341)) = box27679_10_gram63_run0 := by decide +kernel

private def box27679_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram63_run0.bind (run row27679Orientation.signs 3 0xa175a17475a3))).map Grid.toRows)
private def box27679_10_gram63_run32 : Option (Grid 12) := box27679_10_gram63_run32Rows.map Grid.ofRows
private theorem box27679_10_gram63_run32_eq : (box27679_10_gram63_run0.bind (run row27679Orientation.signs 3 0xa175a17475a3)) = box27679_10_gram63_run32 := by decide +kernel

private theorem box27679_10_gram63_run : box27679_10_gram62_left.bind (run row27679Orientation.signs 35 0xa175a17475a3a4535471a371a3212130321053a7a387a175a174a35475a3a453a47154715341a821a32121303210a397a387a175a47382732173756354718271327175417341) = box27679_10_gram63_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0xa175a17475a3a4535471a371a3212130321053a7a387a175a174a35475a3a453a47154715341a821a32121303210a397a387a175a47382732173756354718271327175417341 box27679_10_gram63_run0_eq (box27679_10_gram63_run32_eq)

def box27679_10_gram63 : Tree 12 := .close 35 0xa175a17475a3a4535471a371a3212130321053a7a387a175a174a35475a3a453a47154715341a821a32121303210a397a387a175a47382732173756354718271327175417341
private theorem box27679_10_gram63_checked : box27679_10_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram63_run (by decide +kernel)

private def box27679_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram62_right.bind (run row27679Orientation.signs 19 0x73a553a7a387a854a354a453a4715471851085a7a17575a3a397a38780737563504397417341))).map Grid.toRows)
private def box27679_10_gram64_run0 : Option (Grid 12) := box27679_10_gram64_run0Rows.map Grid.ofRows
private theorem box27679_10_gram64_run0_eq : (box27679_10_gram62_right.bind (run row27679Orientation.signs 19 0x73a553a7a387a854a354a453a4715471851085a7a17575a3a397a38780737563504397417341)) = box27679_10_gram64_run0 := by decide +kernel

private theorem box27679_10_gram64_run : box27679_10_gram62_right.bind (run row27679Orientation.signs 19 0x73a553a7a387a854a354a453a4715471851085a7a17575a3a397a38780737563504397417341) = box27679_10_gram64_run0 :=
  box27679_10_gram64_run0_eq

def box27679_10_gram64 : Tree 12 := .close 19 0x73a553a7a387a854a354a453a4715471851085a7a17575a3a397a38780737563504397417341
private theorem box27679_10_gram64_checked : box27679_10_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram64_run (by decide +kernel)

def box27679_10_gram62 : Tree 12 := .split 25 0x53413210547121303210a3877563534121303210a89754719741984021738073914390438043327175417341704154314031 1 7 (-107914260665260) box27679_10_gram63 box27679_10_gram64
private theorem box27679_10_gram62_checked : box27679_10_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram61_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram62_run box27679_10_gram62_left_eq box27679_10_gram62_right_eq box27679_10_gram63_checked box27679_10_gram64_checked

private def box27679_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram61_right.bind (run row27679Orientation.signs 4 0x9143904380434031))).map Grid.toRows)
private def box27679_10_gram65_run0 : Option (Grid 12) := box27679_10_gram65_run0Rows.map Grid.ofRows
private theorem box27679_10_gram65_run0_eq : (box27679_10_gram61_right.bind (run row27679Orientation.signs 4 0x9143904380434031)) = box27679_10_gram65_run0 := by decide +kernel

private theorem box27679_10_gram65_run : box27679_10_gram61_right.bind (run row27679Orientation.signs 4 0x9143904380434031) = box27679_10_gram65_run0 :=
  box27679_10_gram65_run0_eq

private def box27679_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram65_run0 0 0 1 7 (-107914260665260) false).map Grid.toRows)
private def box27679_10_gram65_left : Option (Grid 12) := box27679_10_gram65_leftRows.map Grid.ofRows
private theorem box27679_10_gram65_left_eq : splitChild? row27679Orientation.signs box27679_10_gram65_run0 0 0 1 7 (-107914260665260) false = box27679_10_gram65_left := by decide +kernel

private def box27679_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram65_run0 0 0 1 7 (-107914260665260) true).map Grid.toRows)
private def box27679_10_gram65_right : Option (Grid 12) := box27679_10_gram65_rightRows.map Grid.ofRows
private theorem box27679_10_gram65_right_eq : splitChild? row27679Orientation.signs box27679_10_gram65_run0 0 0 1 7 (-107914260665260) true = box27679_10_gram65_right := by decide +kernel

private def box27679_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram65_left.bind (run row27679Orientation.signs 32 0xa875a8b475838573a4538453a47154718540a8b985a784a753a7a38773a5a975a8759875a475a375a175a174a85475a39853a45395715471a9b0854085a753a7a387a375a854a05475a3a073a453a4715471534150418540a387a175a174a854a35475a3a453a47154715341a32185402130321085a7a17575a3a973a132547121303210a38721303210a897a397a087756398409740a8b4b084b083217380733271754173417041))).map Grid.toRows)
private def box27679_10_gram66_run0 : Option (Grid 12) := box27679_10_gram66_run0Rows.map Grid.ofRows
private theorem box27679_10_gram66_run0_eq : (box27679_10_gram65_left.bind (run row27679Orientation.signs 32 0xa875a8b475838573a4538453a47154718540a8b985a784a753a7a38773a5a975a8759875a475a375a175a174a85475a39853a45395715471a9b0854085a753a7a387a375a854a05475a3a073a453a4715471534150418540a387a175a174a854a35475a3a453a47154715341a32185402130321085a7a17575a3a973a132547121303210a38721303210a897a397a087756398409740a8b4b084b083217380733271754173417041)) = box27679_10_gram66_run0 := by decide +kernel

private def box27679_10_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram66_run0.bind (run row27679Orientation.signs 32 0xa875a8b475838573a4538453a47154718540a8b985a784a753a7a38773a5a975a8759875a475a375a175a174a85475a39853a45395715471a9b0854085a753a7a387a375a854a05475a3a073a453a4715471534150418540a387a175a174a854a35475a3a453a471))).map Grid.toRows)
private def box27679_10_gram66_run32 : Option (Grid 12) := box27679_10_gram66_run32Rows.map Grid.ofRows
private theorem box27679_10_gram66_run32_eq : (box27679_10_gram66_run0.bind (run row27679Orientation.signs 32 0xa875a8b475838573a4538453a47154718540a8b985a784a753a7a38773a5a975a8759875a475a375a175a174a85475a39853a45395715471a9b0854085a753a7a387a375a854a05475a3a073a453a4715471534150418540a387a175a174a854a35475a3a453a471)) = box27679_10_gram66_run32 := by decide +kernel

private def box27679_10_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram66_run32.bind (run row27679Orientation.signs 20 0xa875a8b475838573a4538453a47154718540a8b985a784a753a7a38773a5a975a8759875a475a375))).map Grid.toRows)
private def box27679_10_gram66_run64 : Option (Grid 12) := box27679_10_gram66_run64Rows.map Grid.ofRows
private theorem box27679_10_gram66_run64_eq : (box27679_10_gram66_run32.bind (run row27679Orientation.signs 20 0xa875a8b475838573a4538453a47154718540a8b985a784a753a7a38773a5a975a8759875a475a375)) = box27679_10_gram66_run64 := by decide +kernel

private theorem box27679_10_gram66_run : box27679_10_gram65_left.bind (run row27679Orientation.signs 84 0xa875a8b475838573a4538453a47154718540a8b985a784a753a7a38773a5a975a8759875a475a375a175a174a85475a39853a45395715471a9b0854085a753a7a387a375a854a05475a3a073a453a4715471534150418540a387a175a174a854a35475a3a453a47154715341a32185402130321085a7a17575a3a973a132547121303210a38721303210a897a397a087756398409740a8b4b084b083217380733271754173417041) = box27679_10_gram66_run64 :=
  run_from_eq row27679Orientation.signs 32 52 0xa875a8b475838573a4538453a47154718540a8b985a784a753a7a38773a5a975a8759875a475a375a175a174a85475a39853a45395715471a9b0854085a753a7a387a375a854a05475a3a073a453a4715471534150418540a387a175a174a854a35475a3a453a47154715341a32185402130321085a7a17575a3a973a132547121303210a38721303210a897a397a087756398409740a8b4b084b083217380733271754173417041 box27679_10_gram66_run0_eq (run_from_eq row27679Orientation.signs 32 20 0xa875a8b475838573a4538453a47154718540a8b985a784a753a7a38773a5a975a8759875a475a375a175a174a85475a39853a45395715471a9b0854085a753a7a387a375a854a05475a3a073a453a4715471534150418540a387a175a174a854a35475a3a453a471 box27679_10_gram66_run32_eq (box27679_10_gram66_run64_eq))

def box27679_10_gram66 : Tree 12 := .close 84 0xa875a8b475838573a4538453a47154718540a8b985a784a753a7a38773a5a975a8759875a475a375a175a174a85475a39853a45395715471a9b0854085a753a7a387a375a854a05475a3a073a453a4715471534150418540a387a175a174a854a35475a3a453a47154715341a32185402130321085a7a17575a3a973a132547121303210a38721303210a897a397a087756398409740a8b4b084b083217380733271754173417041
private theorem box27679_10_gram66_checked : box27679_10_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram66_run (by decide +kernel)

private def box27679_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram65_right.bind (run row27679Orientation.signs 14 0x5341547175a3a387a897a39750419840807375635471974173417041))).map Grid.toRows)
private def box27679_10_gram67_run0 : Option (Grid 12) := box27679_10_gram67_run0Rows.map Grid.ofRows
private theorem box27679_10_gram67_run0_eq : (box27679_10_gram65_right.bind (run row27679Orientation.signs 14 0x5341547175a3a387a897a39750419840807375635471974173417041)) = box27679_10_gram67_run0 := by decide +kernel

private theorem box27679_10_gram67_run : box27679_10_gram65_right.bind (run row27679Orientation.signs 14 0x5341547175a3a387a897a39750419840807375635471974173417041) = box27679_10_gram67_run0 :=
  box27679_10_gram67_run0_eq

private def box27679_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram67_run0 0 0 3 4 (141653460223802) false).map Grid.toRows)
private def box27679_10_gram67_left : Option (Grid 12) := box27679_10_gram67_leftRows.map Grid.ofRows
private theorem box27679_10_gram67_left_eq : splitChild? row27679Orientation.signs box27679_10_gram67_run0 0 0 3 4 (141653460223802) false = box27679_10_gram67_left := by decide +kernel

private def box27679_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram67_run0 0 0 3 4 (141653460223802) true).map Grid.toRows)
private def box27679_10_gram67_right : Option (Grid 12) := box27679_10_gram67_rightRows.map Grid.ofRows
private theorem box27679_10_gram67_right_eq : splitChild? row27679Orientation.signs box27679_10_gram67_run0 0 0 3 4 (141653460223802) true = box27679_10_gram67_right := by decide +kernel

private def box27679_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram67_left.bind (run row27679Orientation.signs 32 0xa8b9a9b8a975a87575a38573a87195718571a371a34185a7a497a387a187a895a175a17475a38193a9739873a453987195718571974185a7a397a387817398439143754173415431))).map Grid.toRows)
private def box27679_10_gram68_run0 : Option (Grid 12) := box27679_10_gram68_run0Rows.map Grid.ofRows
private theorem box27679_10_gram68_run0_eq : (box27679_10_gram67_left.bind (run row27679Orientation.signs 32 0xa8b9a9b8a975a87575a38573a87195718571a371a34185a7a497a387a187a895a175a17475a38193a9739873a453987195718571974185a7a397a387817398439143754173415431)) = box27679_10_gram68_run0 := by decide +kernel

private def box27679_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram68_run0.bind (run row27679Orientation.signs 4 0xa8b9a9b8a975a875))).map Grid.toRows)
private def box27679_10_gram68_run32 : Option (Grid 12) := box27679_10_gram68_run32Rows.map Grid.ofRows
private theorem box27679_10_gram68_run32_eq : (box27679_10_gram68_run0.bind (run row27679Orientation.signs 4 0xa8b9a9b8a975a875)) = box27679_10_gram68_run32 := by decide +kernel

private theorem box27679_10_gram68_run : box27679_10_gram67_left.bind (run row27679Orientation.signs 36 0xa8b9a9b8a975a87575a38573a87195718571a371a34185a7a497a387a187a895a175a17475a38193a9739873a453987195718571974185a7a397a387817398439143754173415431) = box27679_10_gram68_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0xa8b9a9b8a975a87575a38573a87195718571a371a34185a7a497a387a187a895a175a17475a38193a9739873a453987195718571974185a7a397a387817398439143754173415431 box27679_10_gram68_run0_eq (box27679_10_gram68_run32_eq)

def box27679_10_gram68 : Tree 12 := .close 36 0xa8b9a9b8a975a87575a38573a87195718571a371a34185a7a497a387a187a895a175a17475a38193a9739873a453987195718571974185a7a397a387817398439143754173415431
private theorem box27679_10_gram68_checked : box27679_10_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram68_run (by decide +kernel)

private def box27679_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram67_right.bind (run row27679Orientation.signs 32 0xa8b9a87575a38573a971a8715371a9b085a7a375a175b08475a3a371a051a3415341a387a187a087a895a17575a39571857184715471a9b0b490a490a397a387a087a895a095a8b4b08475a38193a9739873a4539871957185718471974185a7a097a38775a3b0838173807398439143904380437341704150314031))).map Grid.toRows)
private def box27679_10_gram69_run0 : Option (Grid 12) := box27679_10_gram69_run0Rows.map Grid.ofRows
private theorem box27679_10_gram69_run0_eq : (box27679_10_gram67_right.bind (run row27679Orientation.signs 32 0xa8b9a87575a38573a971a8715371a9b085a7a375a175b08475a3a371a051a3415341a387a187a087a895a17575a39571857184715471a9b0b490a490a397a387a087a895a095a8b4b08475a38193a9739873a4539871957185718471974185a7a097a38775a3b0838173807398439143904380437341704150314031)) = box27679_10_gram69_run0 := by decide +kernel

private def box27679_10_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram69_run0.bind (run row27679Orientation.signs 30 0xa8b9a87575a38573a971a8715371a9b085a7a375a175b08475a3a371a051a3415341a387a187a087a895a17575a39571857184715471a9b0b490a490))).map Grid.toRows)
private def box27679_10_gram69_run32 : Option (Grid 12) := box27679_10_gram69_run32Rows.map Grid.ofRows
private theorem box27679_10_gram69_run32_eq : (box27679_10_gram69_run0.bind (run row27679Orientation.signs 30 0xa8b9a87575a38573a971a8715371a9b085a7a375a175b08475a3a371a051a3415341a387a187a087a895a17575a39571857184715471a9b0b490a490)) = box27679_10_gram69_run32 := by decide +kernel

private theorem box27679_10_gram69_run : box27679_10_gram67_right.bind (run row27679Orientation.signs 62 0xa8b9a87575a38573a971a8715371a9b085a7a375a175b08475a3a371a051a3415341a387a187a087a895a17575a39571857184715471a9b0b490a490a397a387a087a895a095a8b4b08475a38193a9739873a4539871957185718471974185a7a097a38775a3b0838173807398439143904380437341704150314031) = box27679_10_gram69_run32 :=
  run_from_eq row27679Orientation.signs 32 30 0xa8b9a87575a38573a971a8715371a9b085a7a375a175b08475a3a371a051a3415341a387a187a087a895a17575a39571857184715471a9b0b490a490a397a387a087a895a095a8b4b08475a38193a9739873a4539871957185718471974185a7a097a38775a3b0838173807398439143904380437341704150314031 box27679_10_gram69_run0_eq (box27679_10_gram69_run32_eq)

def box27679_10_gram69 : Tree 12 := .close 62 0xa8b9a87575a38573a971a8715371a9b085a7a375a175b08475a3a371a051a3415341a387a187a087a895a17575a39571857184715471a9b0b490a490a397a387a087a895a095a8b4b08475a38193a9739873a4539871957185718471974185a7a097a38775a3b0838173807398439143904380437341704150314031
private theorem box27679_10_gram69_checked : box27679_10_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram69_run (by decide +kernel)

def box27679_10_gram67 : Tree 12 := .split 14 0x5341547175a3a387a897a39750419840807375635471974173417041 3 4 (141653460223802) box27679_10_gram68 box27679_10_gram69
private theorem box27679_10_gram67_checked : box27679_10_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram65_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram67_run box27679_10_gram67_left_eq box27679_10_gram67_right_eq box27679_10_gram68_checked box27679_10_gram69_checked

def box27679_10_gram65 : Tree 12 := .split 4 0x9143904380434031 1 7 (-107914260665260) box27679_10_gram66 box27679_10_gram67
private theorem box27679_10_gram65_checked : box27679_10_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram65_run box27679_10_gram65_left_eq box27679_10_gram65_right_eq box27679_10_gram66_checked box27679_10_gram67_checked

def box27679_10_gram61 : Tree 12 := .split 0 0x0 3 4 (136740292008727) box27679_10_gram62 box27679_10_gram65
private theorem box27679_10_gram61_checked : box27679_10_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram61_run box27679_10_gram61_left_eq box27679_10_gram61_right_eq box27679_10_gram62_checked box27679_10_gram65_checked

def box27679_10_gram55 : Tree 12 := .split 2 0x75415431 1 7 (-117192987532039) box27679_10_gram56 box27679_10_gram61
theorem box27679_10_gram55_checked : box27679_10_gram55.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram55_run box27679_10_gram55_left_eq box27679_10_gram55_right_eq box27679_10_gram56_checked box27679_10_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
