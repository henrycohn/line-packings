module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram92_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_12_gram93_run0 : Option (Grid 12) := box18909_12_gram93_run0Rows.map Grid.ofRows
private theorem box18909_12_gram93_run0_eq : (box18909_12_gram92_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_12_gram93_run0 := by decide +kernel

private theorem box18909_12_gram93_run : box18909_12_gram92_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_12_gram93_run0 :=
  box18909_12_gram93_run0_eq

private def box18909_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram93_run0 0 0 1 9 (55829898340168) false).map Grid.toRows)
private def box18909_12_gram93_left : Option (Grid 12) := box18909_12_gram93_leftRows.map Grid.ofRows
private theorem box18909_12_gram93_left_eq : splitChild? row18909Orientation.signs box18909_12_gram93_run0 0 0 1 9 (55829898340168) false = box18909_12_gram93_left := by decide +kernel

private def box18909_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram93_run0 0 0 1 9 (55829898340168) true).map Grid.toRows)
private def box18909_12_gram93_right : Option (Grid 12) := box18909_12_gram93_rightRows.map Grid.ofRows
private theorem box18909_12_gram93_right_eq : splitChild? row18909Orientation.signs box18909_12_gram93_run0 0 0 1 9 (55829898340168) true = box18909_12_gram93_right := by decide +kernel

private def box18909_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram93_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_12_gram94_run0 : Option (Grid 12) := box18909_12_gram94_run0Rows.map Grid.ofRows
private theorem box18909_12_gram94_run0_eq : (box18909_12_gram93_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_12_gram94_run0 := by decide +kernel

private theorem box18909_12_gram94_run : box18909_12_gram93_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_12_gram94_run0 :=
  box18909_12_gram94_run0_eq

private def box18909_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram94_run0 0 0 3 9 (-45302075980455) false).map Grid.toRows)
private def box18909_12_gram94_left : Option (Grid 12) := box18909_12_gram94_leftRows.map Grid.ofRows
private theorem box18909_12_gram94_left_eq : splitChild? row18909Orientation.signs box18909_12_gram94_run0 0 0 3 9 (-45302075980455) false = box18909_12_gram94_left := by decide +kernel

private def box18909_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram94_run0 0 0 3 9 (-45302075980455) true).map Grid.toRows)
private def box18909_12_gram94_right : Option (Grid 12) := box18909_12_gram94_rightRows.map Grid.ofRows
private theorem box18909_12_gram94_right_eq : splitChild? row18909Orientation.signs box18909_12_gram94_run0 0 0 3 9 (-45302075980455) true = box18909_12_gram94_right := by decide +kernel

private def box18909_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram94_left.bind (run row18909Orientation.signs 2 0x63979031))).map Grid.toRows)
private def box18909_12_gram95_run0 : Option (Grid 12) := box18909_12_gram95_run0Rows.map Grid.ofRows
private theorem box18909_12_gram95_run0_eq : (box18909_12_gram94_left.bind (run row18909Orientation.signs 2 0x63979031)) = box18909_12_gram95_run0 := by decide +kernel

private theorem box18909_12_gram95_run : box18909_12_gram94_left.bind (run row18909Orientation.signs 2 0x63979031) = box18909_12_gram95_run0 :=
  box18909_12_gram95_run0_eq

private def box18909_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram95_run0 0 0 5 9 (16189681705828) false).map Grid.toRows)
private def box18909_12_gram95_left : Option (Grid 12) := box18909_12_gram95_leftRows.map Grid.ofRows
private theorem box18909_12_gram95_left_eq : splitChild? row18909Orientation.signs box18909_12_gram95_run0 0 0 5 9 (16189681705828) false = box18909_12_gram95_left := by decide +kernel

private def box18909_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram95_run0 0 0 5 9 (16189681705828) true).map Grid.toRows)
private def box18909_12_gram95_right : Option (Grid 12) := box18909_12_gram95_rightRows.map Grid.ofRows
private theorem box18909_12_gram95_right_eq : splitChild? row18909Orientation.signs box18909_12_gram95_run0 0 0 5 9 (16189681705828) true = box18909_12_gram95_right := by decide +kernel

private def box18909_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram95_left.bind (run row18909Orientation.signs 27 0x725361727691213032102153617276917293925361727691769372936193725363926390213032102153609221303210925321535391))).map Grid.toRows)
private def box18909_12_gram96_run0 : Option (Grid 12) := box18909_12_gram96_run0Rows.map Grid.ofRows
private theorem box18909_12_gram96_run0_eq : (box18909_12_gram95_left.bind (run row18909Orientation.signs 27 0x725361727691213032102153617276917293925361727691769372936193725363926390213032102153609221303210925321535391)) = box18909_12_gram96_run0 := by decide +kernel

private theorem box18909_12_gram96_run : box18909_12_gram95_left.bind (run row18909Orientation.signs 27 0x725361727691213032102153617276917293925361727691769372936193725363926390213032102153609221303210925321535391) = box18909_12_gram96_run0 :=
  box18909_12_gram96_run0_eq

private def box18909_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram96_run0 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram96_left : Option (Grid 12) := box18909_12_gram96_leftRows.map Grid.ofRows
private theorem box18909_12_gram96_left_eq : splitChild? row18909Orientation.signs box18909_12_gram96_run0 0 0 1 9 (41209029912313) false = box18909_12_gram96_left := by decide +kernel

private def box18909_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram96_run0 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram96_right : Option (Grid 12) := box18909_12_gram96_rightRows.map Grid.ofRows
private theorem box18909_12_gram96_right_eq : splitChild? row18909Orientation.signs box18909_12_gram96_run0 0 0 1 9 (41209029912313) true = box18909_12_gram96_right := by decide +kernel

private def box18909_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram96_left.bind (run row18909Orientation.signs 29 0x64958194653290514051502121303210215364913210617276916591213032107293985392537253215361728541503121303210215354915391))).map Grid.toRows)
private def box18909_12_gram97_run0 : Option (Grid 12) := box18909_12_gram97_run0Rows.map Grid.ofRows
private theorem box18909_12_gram97_run0_eq : (box18909_12_gram96_left.bind (run row18909Orientation.signs 29 0x64958194653290514051502121303210215364913210617276916591213032107293985392537253215361728541503121303210215354915391)) = box18909_12_gram97_run0 := by decide +kernel

private theorem box18909_12_gram97_run : box18909_12_gram96_left.bind (run row18909Orientation.signs 29 0x64958194653290514051502121303210215364913210617276916591213032107293985392537253215361728541503121303210215354915391) = box18909_12_gram97_run0 :=
  box18909_12_gram97_run0_eq

private def box18909_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram97_run0 0 0 3 9 (-54659033228454) false).map Grid.toRows)
private def box18909_12_gram97_left : Option (Grid 12) := box18909_12_gram97_leftRows.map Grid.ofRows
private theorem box18909_12_gram97_left_eq : splitChild? row18909Orientation.signs box18909_12_gram97_run0 0 0 3 9 (-54659033228454) false = box18909_12_gram97_left := by decide +kernel

private def box18909_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram97_run0 0 0 3 9 (-54659033228454) true).map Grid.toRows)
private def box18909_12_gram97_right : Option (Grid 12) := box18909_12_gram97_rightRows.map Grid.ofRows
private theorem box18909_12_gram97_right_eq : splitChild? row18909Orientation.signs box18909_12_gram97_run0 0 0 3 9 (-54659033228454) true = box18909_12_gram97_right := by decide +kernel

private def box18909_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram97_left.bind (run row18909Orientation.signs 29 0x50424051542150214280829642968695649592539832653282312130321063978296639586948594819498539253215353919840854021303210))).map Grid.toRows)
private def box18909_12_gram98_run0 : Option (Grid 12) := box18909_12_gram98_run0Rows.map Grid.ofRows
private theorem box18909_12_gram98_run0_eq : (box18909_12_gram97_left.bind (run row18909Orientation.signs 29 0x50424051542150214280829642968695649592539832653282312130321063978296639586948594819498539253215353919840854021303210)) = box18909_12_gram98_run0 := by decide +kernel

private theorem box18909_12_gram98_run : box18909_12_gram97_left.bind (run row18909Orientation.signs 29 0x50424051542150214280829642968695649592539832653282312130321063978296639586948594819498539253215353919840854021303210) = box18909_12_gram98_run0 :=
  box18909_12_gram98_run0_eq

def box18909_12_gram98 : Tree 12 := .close 29 0x50424051542150214280829642968695649592539832653282312130321063978296639586948594819498539253215353919840854021303210
private theorem box18909_12_gram98_checked : box18909_12_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram97_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram98_run (by decide +kernel)

private def box18909_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram97_right.bind (run row18909Orientation.signs 18 0x986298328231864081203210829686958694819498539253215360326391539182318540))).map Grid.toRows)
private def box18909_12_gram99_run0 : Option (Grid 12) := box18909_12_gram99_run0Rows.map Grid.ofRows
private theorem box18909_12_gram99_run0_eq : (box18909_12_gram97_right.bind (run row18909Orientation.signs 18 0x986298328231864081203210829686958694819498539253215360326391539182318540)) = box18909_12_gram99_run0 := by decide +kernel

private theorem box18909_12_gram99_run : box18909_12_gram97_right.bind (run row18909Orientation.signs 18 0x986298328231864081203210829686958694819498539253215360326391539182318540) = box18909_12_gram99_run0 :=
  box18909_12_gram99_run0_eq

def box18909_12_gram99 : Tree 12 := .close 18 0x986298328231864081203210829686958694819498539253215360326391539182318540
private theorem box18909_12_gram99_checked : box18909_12_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram97_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram99_run (by decide +kernel)

def box18909_12_gram97 : Tree 12 := .split 29 0x64958194653290514051502121303210215364913210617276916591213032107293985392537253215361728541503121303210215354915391 3 9 (-54659033228454) box18909_12_gram98 box18909_12_gram99
private theorem box18909_12_gram97_checked : box18909_12_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram96_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram97_run box18909_12_gram97_left_eq box18909_12_gram97_right_eq box18909_12_gram98_checked box18909_12_gram99_checked

private def box18909_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram96_right.bind (run row18909Orientation.signs 23 0x41838163814363526152653265916391439121303210219643956194649392536172769154916391539121303210))).map Grid.toRows)
private def box18909_12_gram100_run0 : Option (Grid 12) := box18909_12_gram100_run0Rows.map Grid.ofRows
private theorem box18909_12_gram100_run0_eq : (box18909_12_gram96_right.bind (run row18909Orientation.signs 23 0x41838163814363526152653265916391439121303210219643956194649392536172769154916391539121303210)) = box18909_12_gram100_run0 := by decide +kernel

private theorem box18909_12_gram100_run : box18909_12_gram96_right.bind (run row18909Orientation.signs 23 0x41838163814363526152653265916391439121303210219643956194649392536172769154916391539121303210) = box18909_12_gram100_run0 :=
  box18909_12_gram100_run0_eq

def box18909_12_gram100 : Tree 12 := .close 23 0x41838163814363526152653265916391439121303210219643956194649392536172769154916391539121303210
private theorem box18909_12_gram100_checked : box18909_12_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram96_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram100_run (by decide +kernel)

def box18909_12_gram96 : Tree 12 := .split 27 0x725361727691213032102153617276917293925361727691769372936193725363926390213032102153609221303210925321535391 1 9 (41209029912313) box18909_12_gram97 box18909_12_gram100
private theorem box18909_12_gram96_checked : box18909_12_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram95_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram96_run box18909_12_gram96_left_eq box18909_12_gram96_right_eq box18909_12_gram97_checked box18909_12_gram100_checked

private def box18909_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram95_right.bind (run row18909Orientation.signs 26 0x21536392617276917291729392536172769172912130321076937293619321536392639021303210439592532153549153919051))).map Grid.toRows)
private def box18909_12_gram101_run0 : Option (Grid 12) := box18909_12_gram101_run0Rows.map Grid.ofRows
private theorem box18909_12_gram101_run0_eq : (box18909_12_gram95_right.bind (run row18909Orientation.signs 26 0x21536392617276917291729392536172769172912130321076937293619321536392639021303210439592532153549153919051)) = box18909_12_gram101_run0 := by decide +kernel

private theorem box18909_12_gram101_run : box18909_12_gram95_right.bind (run row18909Orientation.signs 26 0x21536392617276917291729392536172769172912130321076937293619321536392639021303210439592532153549153919051) = box18909_12_gram101_run0 :=
  box18909_12_gram101_run0_eq

private def box18909_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram101_run0 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram101_left : Option (Grid 12) := box18909_12_gram101_leftRows.map Grid.ofRows
private theorem box18909_12_gram101_left_eq : splitChild? row18909Orientation.signs box18909_12_gram101_run0 0 0 1 9 (41209029912313) false = box18909_12_gram101_left := by decide +kernel

private def box18909_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram101_run0 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram101_right : Option (Grid 12) := box18909_12_gram101_rightRows.map Grid.ofRows
private theorem box18909_12_gram101_right_eq : splitChild? row18909Orientation.signs box18909_12_gram101_run0 0 0 1 9 (41209029912313) true = box18909_12_gram101_right := by decide +kernel

private def box18909_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram101_left.bind (run row18909Orientation.signs 32 0x428082964296985386536392659192519231823142318650854081402130531032102153647261726532603276916591749163917291435192514251405185415031502121303210729392532153617276915491539121303210))).map Grid.toRows)
private def box18909_12_gram102_run0 : Option (Grid 12) := box18909_12_gram102_run0Rows.map Grid.ofRows
private theorem box18909_12_gram102_run0_eq : (box18909_12_gram101_left.bind (run row18909Orientation.signs 32 0x428082964296985386536392659192519231823142318650854081402130531032102153647261726532603276916591749163917291435192514251405185415031502121303210729392532153617276915491539121303210)) = box18909_12_gram102_run0 := by decide +kernel

private def box18909_12_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram102_run0.bind (run row18909Orientation.signs 13 0x4280829642969853865363926591925192318231423186508540))).map Grid.toRows)
private def box18909_12_gram102_run32 : Option (Grid 12) := box18909_12_gram102_run32Rows.map Grid.ofRows
private theorem box18909_12_gram102_run32_eq : (box18909_12_gram102_run0.bind (run row18909Orientation.signs 13 0x4280829642969853865363926591925192318231423186508540)) = box18909_12_gram102_run32 := by decide +kernel

private theorem box18909_12_gram102_run : box18909_12_gram101_left.bind (run row18909Orientation.signs 45 0x428082964296985386536392659192519231823142318650854081402130531032102153647261726532603276916591749163917291435192514251405185415031502121303210729392532153617276915491539121303210) = box18909_12_gram102_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x428082964296985386536392659192519231823142318650854081402130531032102153647261726532603276916591749163917291435192514251405185415031502121303210729392532153617276915491539121303210 box18909_12_gram102_run0_eq (box18909_12_gram102_run32_eq)

def box18909_12_gram102 : Tree 12 := .close 45 0x428082964296985386536392659192519231823142318650854081402130531032102153647261726532603276916591749163917291435192514251405185415031502121303210729392532153617276915491539121303210
private theorem box18909_12_gram102_checked : box18909_12_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram101_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram102_run (by decide +kernel)

private def box18909_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram101_right.bind (run row18909Orientation.signs 11 0x31202196619464939253617276915391729121303210))).map Grid.toRows)
private def box18909_12_gram103_run0 : Option (Grid 12) := box18909_12_gram103_run0Rows.map Grid.ofRows
private theorem box18909_12_gram103_run0_eq : (box18909_12_gram101_right.bind (run row18909Orientation.signs 11 0x31202196619464939253617276915391729121303210)) = box18909_12_gram103_run0 := by decide +kernel

private theorem box18909_12_gram103_run : box18909_12_gram101_right.bind (run row18909Orientation.signs 11 0x31202196619464939253617276915391729121303210) = box18909_12_gram103_run0 :=
  box18909_12_gram103_run0_eq

def box18909_12_gram103 : Tree 12 := .close 11 0x31202196619464939253617276915391729121303210
private theorem box18909_12_gram103_checked : box18909_12_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram101_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram103_run (by decide +kernel)

def box18909_12_gram101 : Tree 12 := .split 26 0x21536392617276917291729392536172769172912130321076937293619321536392639021303210439592532153549153919051 1 9 (41209029912313) box18909_12_gram102 box18909_12_gram103
private theorem box18909_12_gram101_checked : box18909_12_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram95_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram101_run box18909_12_gram101_left_eq box18909_12_gram101_right_eq box18909_12_gram102_checked box18909_12_gram103_checked

def box18909_12_gram95 : Tree 12 := .split 2 0x63979031 5 9 (16189681705828) box18909_12_gram96 box18909_12_gram101
private theorem box18909_12_gram95_checked : box18909_12_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram94_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram95_run box18909_12_gram95_left_eq box18909_12_gram95_right_eq box18909_12_gram96_checked box18909_12_gram101_checked

private def box18909_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram94_right.bind (run row18909Orientation.signs 13 0x6193765321536392923163902130321021536092539192319031))).map Grid.toRows)
private def box18909_12_gram104_run0 : Option (Grid 12) := box18909_12_gram104_run0Rows.map Grid.ofRows
private theorem box18909_12_gram104_run0_eq : (box18909_12_gram94_right.bind (run row18909Orientation.signs 13 0x6193765321536392923163902130321021536092539192319031)) = box18909_12_gram104_run0 := by decide +kernel

private theorem box18909_12_gram104_run : box18909_12_gram94_right.bind (run row18909Orientation.signs 13 0x6193765321536392923163902130321021536092539192319031) = box18909_12_gram104_run0 :=
  box18909_12_gram104_run0_eq

private def box18909_12_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram104_run0 0 0 5 9 (16189681705828) false).map Grid.toRows)
private def box18909_12_gram104_left : Option (Grid 12) := box18909_12_gram104_leftRows.map Grid.ofRows
private theorem box18909_12_gram104_left_eq : splitChild? row18909Orientation.signs box18909_12_gram104_run0 0 0 5 9 (16189681705828) false = box18909_12_gram104_left := by decide +kernel

private def box18909_12_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram104_run0 0 0 5 9 (16189681705828) true).map Grid.toRows)
private def box18909_12_gram104_right : Option (Grid 12) := box18909_12_gram104_rightRows.map Grid.ofRows
private theorem box18909_12_gram104_right_eq : splitChild? row18909Orientation.signs box18909_12_gram104_run0 0 0 5 9 (16189681705828) true = box18909_12_gram104_right := by decide +kernel

private def box18909_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram104_left.bind (run row18909Orientation.signs 18 0x725361727691854142312130321042964395937575937293925372532153549121303210))).map Grid.toRows)
private def box18909_12_gram105_run0 : Option (Grid 12) := box18909_12_gram105_run0Rows.map Grid.ofRows
private theorem box18909_12_gram105_run0_eq : (box18909_12_gram104_left.bind (run row18909Orientation.signs 18 0x725361727691854142312130321042964395937575937293925372532153549121303210)) = box18909_12_gram105_run0 := by decide +kernel

private theorem box18909_12_gram105_run : box18909_12_gram104_left.bind (run row18909Orientation.signs 18 0x725361727691854142312130321042964395937575937293925372532153549121303210) = box18909_12_gram105_run0 :=
  box18909_12_gram105_run0_eq

private def box18909_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram105_run0 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram105_left : Option (Grid 12) := box18909_12_gram105_leftRows.map Grid.ofRows
private theorem box18909_12_gram105_left_eq : splitChild? row18909Orientation.signs box18909_12_gram105_run0 0 0 1 9 (41209029912313) false = box18909_12_gram105_left := by decide +kernel

private def box18909_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram105_run0 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram105_right : Option (Grid 12) := box18909_12_gram105_rightRows.map Grid.ofRows
private theorem box18909_12_gram105_right_eq : splitChild? row18909Orientation.signs box18909_12_gram105_run0 0 0 1 9 (41209029912313) true = box18909_12_gram105_right := by decide +kernel

private def box18909_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram105_left.bind (run row18909Orientation.signs 32 0x916565836183857381738753639261728762769172918631923182318650854081402130321082b6b296b9a56395a97593757293925321536392609261727691659172519051405192315031532150212130321061947593729371939253215361727691549153919231))).map Grid.toRows)
private def box18909_12_gram106_run0 : Option (Grid 12) := box18909_12_gram106_run0Rows.map Grid.ofRows
private theorem box18909_12_gram106_run0_eq : (box18909_12_gram105_left.bind (run row18909Orientation.signs 32 0x916565836183857381738753639261728762769172918631923182318650854081402130321082b6b296b9a56395a97593757293925321536392609261727691659172519051405192315031532150212130321061947593729371939253215361727691549153919231)) = box18909_12_gram106_run0 := by decide +kernel

private def box18909_12_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram106_run0.bind (run row18909Orientation.signs 21 0x916565836183857381738753639261728762769172918631923182318650854081402130321082b6b296))).map Grid.toRows)
private def box18909_12_gram106_run32 : Option (Grid 12) := box18909_12_gram106_run32Rows.map Grid.ofRows
private theorem box18909_12_gram106_run32_eq : (box18909_12_gram106_run0.bind (run row18909Orientation.signs 21 0x916565836183857381738753639261728762769172918631923182318650854081402130321082b6b296)) = box18909_12_gram106_run32 := by decide +kernel

private theorem box18909_12_gram106_run : box18909_12_gram105_left.bind (run row18909Orientation.signs 53 0x916565836183857381738753639261728762769172918631923182318650854081402130321082b6b296b9a56395a97593757293925321536392609261727691659172519051405192315031532150212130321061947593729371939253215361727691549153919231) = box18909_12_gram106_run32 :=
  run_from_eq row18909Orientation.signs 32 21 0x916565836183857381738753639261728762769172918631923182318650854081402130321082b6b296b9a56395a97593757293925321536392609261727691659172519051405192315031532150212130321061947593729371939253215361727691549153919231 box18909_12_gram106_run0_eq (box18909_12_gram106_run32_eq)

def box18909_12_gram106 : Tree 12 := .close 53 0x916565836183857381738753639261728762769172918631923182318650854081402130321082b6b296b9a56395a97593757293925321536392609261727691659172519051405192315031532150212130321061947593729371939253215361727691549153919231
private theorem box18909_12_gram106_checked : box18909_12_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram105_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram106_run (by decide +kernel)

private def box18909_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram105_right.bind (run row18909Orientation.signs 7 0x3120219661946472617276917491))).map Grid.toRows)
private def box18909_12_gram107_run0 : Option (Grid 12) := box18909_12_gram107_run0Rows.map Grid.ofRows
private theorem box18909_12_gram107_run0_eq : (box18909_12_gram105_right.bind (run row18909Orientation.signs 7 0x3120219661946472617276917491)) = box18909_12_gram107_run0 := by decide +kernel

private theorem box18909_12_gram107_run : box18909_12_gram105_right.bind (run row18909Orientation.signs 7 0x3120219661946472617276917491) = box18909_12_gram107_run0 :=
  box18909_12_gram107_run0_eq

def box18909_12_gram107 : Tree 12 := .close 7 0x3120219661946472617276917491
private theorem box18909_12_gram107_checked : box18909_12_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram105_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram107_run (by decide +kernel)

def box18909_12_gram105 : Tree 12 := .split 18 0x725361727691854142312130321042964395937575937293925372532153549121303210 1 9 (41209029912313) box18909_12_gram106 box18909_12_gram107
private theorem box18909_12_gram105_checked : box18909_12_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram104_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram105_run box18909_12_gram105_left_eq box18909_12_gram105_right_eq box18909_12_gram106_checked box18909_12_gram107_checked

private def box18909_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram104_right.bind (run row18909Orientation.signs 32 0x312021966194925364726172913276917291923121305310321042962196619492536472617291327691749153917291923142315021213053103210429643957293719392532153617291327691729150212130531032107293925321539231503150212130321021535491539121303210))).map Grid.toRows)
private def box18909_12_gram108_run0 : Option (Grid 12) := box18909_12_gram108_run0Rows.map Grid.ofRows
private theorem box18909_12_gram108_run0_eq : (box18909_12_gram104_right.bind (run row18909Orientation.signs 32 0x312021966194925364726172913276917291923121305310321042962196619492536472617291327691749153917291923142315021213053103210429643957293719392532153617291327691729150212130531032107293925321539231503150212130321021535491539121303210)) = box18909_12_gram108_run0 := by decide +kernel

private def box18909_12_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram108_run0.bind (run row18909Orientation.signs 25 0x3120219661949253647261729132769172919231213053103210429621966194925364726172913276917491539172919231))).map Grid.toRows)
private def box18909_12_gram108_run32 : Option (Grid 12) := box18909_12_gram108_run32Rows.map Grid.ofRows
private theorem box18909_12_gram108_run32_eq : (box18909_12_gram108_run0.bind (run row18909Orientation.signs 25 0x3120219661949253647261729132769172919231213053103210429621966194925364726172913276917491539172919231)) = box18909_12_gram108_run32 := by decide +kernel

private theorem box18909_12_gram108_run : box18909_12_gram104_right.bind (run row18909Orientation.signs 57 0x312021966194925364726172913276917291923121305310321042962196619492536472617291327691749153917291923142315021213053103210429643957293719392532153617291327691729150212130531032107293925321539231503150212130321021535491539121303210) = box18909_12_gram108_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x312021966194925364726172913276917291923121305310321042962196619492536472617291327691749153917291923142315021213053103210429643957293719392532153617291327691729150212130531032107293925321539231503150212130321021535491539121303210 box18909_12_gram108_run0_eq (box18909_12_gram108_run32_eq)

def box18909_12_gram108 : Tree 12 := .close 57 0x312021966194925364726172913276917291923121305310321042962196619492536472617291327691749153917291923142315021213053103210429643957293719392532153617291327691729150212130531032107293925321539231503150212130321021535491539121303210
private theorem box18909_12_gram108_checked : box18909_12_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram104_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram108_run (by decide +kernel)

def box18909_12_gram104 : Tree 12 := .split 13 0x6193765321536392923163902130321021536092539192319031 5 9 (16189681705828) box18909_12_gram105 box18909_12_gram108
private theorem box18909_12_gram104_checked : box18909_12_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram94_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram104_run box18909_12_gram104_left_eq box18909_12_gram104_right_eq box18909_12_gram105_checked box18909_12_gram108_checked

def box18909_12_gram94 : Tree 12 := .split 1 0x6194 3 9 (-45302075980455) box18909_12_gram95 box18909_12_gram104
private theorem box18909_12_gram94_checked : box18909_12_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram93_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram94_run box18909_12_gram94_left_eq box18909_12_gram94_right_eq box18909_12_gram95_checked box18909_12_gram104_checked

private def box18909_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram93_right.bind (run row18909Orientation.signs 10 0x2153213032109253215332104395215354915391))).map Grid.toRows)
private def box18909_12_gram109_run0 : Option (Grid 12) := box18909_12_gram109_run0Rows.map Grid.ofRows
private theorem box18909_12_gram109_run0_eq : (box18909_12_gram93_right.bind (run row18909Orientation.signs 10 0x2153213032109253215332104395215354915391)) = box18909_12_gram109_run0 := by decide +kernel

private theorem box18909_12_gram109_run : box18909_12_gram93_right.bind (run row18909Orientation.signs 10 0x2153213032109253215332104395215354915391) = box18909_12_gram109_run0 :=
  box18909_12_gram109_run0_eq

private def box18909_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram109_run0 0 0 3 9 (-45302075980455) false).map Grid.toRows)
private def box18909_12_gram109_left : Option (Grid 12) := box18909_12_gram109_leftRows.map Grid.ofRows
private theorem box18909_12_gram109_left_eq : splitChild? row18909Orientation.signs box18909_12_gram109_run0 0 0 3 9 (-45302075980455) false = box18909_12_gram109_left := by decide +kernel

private def box18909_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram109_run0 0 0 3 9 (-45302075980455) true).map Grid.toRows)
private def box18909_12_gram109_right : Option (Grid 12) := box18909_12_gram109_rightRows.map Grid.ofRows
private theorem box18909_12_gram109_right_eq : splitChild? row18909Orientation.signs box18909_12_gram109_run0 0 0 3 9 (-45302075980455) true = box18909_12_gram109_right := by decide +kernel

private def box18909_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram109_left.bind (run row18909Orientation.signs 9 0x925321536390321021536092539143919031))).map Grid.toRows)
private def box18909_12_gram110_run0 : Option (Grid 12) := box18909_12_gram110_run0Rows.map Grid.ofRows
private theorem box18909_12_gram110_run0_eq : (box18909_12_gram109_left.bind (run row18909Orientation.signs 9 0x925321536390321021536092539143919031)) = box18909_12_gram110_run0 := by decide +kernel

private theorem box18909_12_gram110_run : box18909_12_gram109_left.bind (run row18909Orientation.signs 9 0x925321536390321021536092539143919031) = box18909_12_gram110_run0 :=
  box18909_12_gram110_run0_eq

private def box18909_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram110_run0 0 0 5 9 (16189681705828) false).map Grid.toRows)
private def box18909_12_gram110_left : Option (Grid 12) := box18909_12_gram110_leftRows.map Grid.ofRows
private theorem box18909_12_gram110_left_eq : splitChild? row18909Orientation.signs box18909_12_gram110_run0 0 0 5 9 (16189681705828) false = box18909_12_gram110_left := by decide +kernel

private def box18909_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram110_run0 0 0 5 9 (16189681705828) true).map Grid.toRows)
private def box18909_12_gram110_right : Option (Grid 12) := box18909_12_gram110_rightRows.map Grid.ofRows
private theorem box18909_12_gram110_right_eq : splitChild? row18909Orientation.signs box18909_12_gram110_run0 0 0 5 9 (16189681705828) true = box18909_12_gram110_right := by decide +kernel

private def box18909_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram110_left.bind (run row18909Orientation.signs 29 0x10636352615260526532639132106594619465936493215363526591547150312130321065946194659364936193215363925491539121303210))).map Grid.toRows)
private def box18909_12_gram111_run0 : Option (Grid 12) := box18909_12_gram111_run0Rows.map Grid.ofRows
private theorem box18909_12_gram111_run0_eq : (box18909_12_gram110_left.bind (run row18909Orientation.signs 29 0x10636352615260526532639132106594619465936493215363526591547150312130321065946194659364936193215363925491539121303210)) = box18909_12_gram111_run0 := by decide +kernel

private theorem box18909_12_gram111_run : box18909_12_gram110_left.bind (run row18909Orientation.signs 29 0x10636352615260526532639132106594619465936493215363526591547150312130321065946194659364936193215363925491539121303210) = box18909_12_gram111_run0 :=
  box18909_12_gram111_run0_eq

def box18909_12_gram111 : Tree 12 := .close 29 0x10636352615260526532639132106594619465936493215363526591547150312130321065946194659364936193215363925491539121303210
private theorem box18909_12_gram111_checked : box18909_12_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram110_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram111_run (by decide +kernel)

private def box18909_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram110_right.bind (run row18909Orientation.signs 19 0x3120219661956594619464536352653265916391619465936493619363923210925321303210))).map Grid.toRows)
private def box18909_12_gram112_run0 : Option (Grid 12) := box18909_12_gram112_run0Rows.map Grid.ofRows
private theorem box18909_12_gram112_run0_eq : (box18909_12_gram110_right.bind (run row18909Orientation.signs 19 0x3120219661956594619464536352653265916391619465936493619363923210925321303210)) = box18909_12_gram112_run0 := by decide +kernel

private theorem box18909_12_gram112_run : box18909_12_gram110_right.bind (run row18909Orientation.signs 19 0x3120219661956594619464536352653265916391619465936493619363923210925321303210) = box18909_12_gram112_run0 :=
  box18909_12_gram112_run0_eq

def box18909_12_gram112 : Tree 12 := .close 19 0x3120219661956594619464536352653265916391619465936493619363923210925321303210
private theorem box18909_12_gram112_checked : box18909_12_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram110_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram112_run (by decide +kernel)

def box18909_12_gram110 : Tree 12 := .split 9 0x925321536390321021536092539143919031 5 9 (16189681705828) box18909_12_gram111 box18909_12_gram112
private theorem box18909_12_gram110_checked : box18909_12_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram109_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram110_run box18909_12_gram110_left_eq box18909_12_gram110_right_eq box18909_12_gram111_checked box18909_12_gram112_checked

private def box18909_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram109_right.bind (run row18909Orientation.signs 11 0x64936392547163903210925360924391903121303210))).map Grid.toRows)
private def box18909_12_gram113_run0 : Option (Grid 12) := box18909_12_gram113_run0Rows.map Grid.ofRows
private theorem box18909_12_gram113_run0_eq : (box18909_12_gram109_right.bind (run row18909Orientation.signs 11 0x64936392547163903210925360924391903121303210)) = box18909_12_gram113_run0 := by decide +kernel

private theorem box18909_12_gram113_run : box18909_12_gram109_right.bind (run row18909Orientation.signs 11 0x64936392547163903210925360924391903121303210) = box18909_12_gram113_run0 :=
  box18909_12_gram113_run0_eq

private def box18909_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram113_run0 0 0 5 9 (16189681705828) false).map Grid.toRows)
private def box18909_12_gram113_left : Option (Grid 12) := box18909_12_gram113_leftRows.map Grid.ofRows
private theorem box18909_12_gram113_left_eq : splitChild? row18909Orientation.signs box18909_12_gram113_run0 0 0 5 9 (16189681705828) false = box18909_12_gram113_left := by decide +kernel

private def box18909_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram113_run0 0 0 5 9 (16189681705828) true).map Grid.toRows)
private def box18909_12_gram113_right : Option (Grid 12) := box18909_12_gram113_rightRows.map Grid.ofRows
private theorem box18909_12_gram113_right_eq : splitChild? row18909Orientation.signs box18909_12_gram113_run0 0 0 5 9 (16189681705828) true = box18909_12_gram113_right := by decide +kernel

private def box18909_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram113_left.bind (run row18909Orientation.signs 30 0x615265326591639121303210219661946493619363523210937565946593649321536352539154712130321071959375659475936593215354915391))).map Grid.toRows)
private def box18909_12_gram114_run0 : Option (Grid 12) := box18909_12_gram114_run0Rows.map Grid.ofRows
private theorem box18909_12_gram114_run0_eq : (box18909_12_gram113_left.bind (run row18909Orientation.signs 30 0x615265326591639121303210219661946493619363523210937565946593649321536352539154712130321071959375659475936593215354915391)) = box18909_12_gram114_run0 := by decide +kernel

private theorem box18909_12_gram114_run : box18909_12_gram113_left.bind (run row18909Orientation.signs 30 0x615265326591639121303210219661946493619363523210937565946593649321536352539154712130321071959375659475936593215354915391) = box18909_12_gram114_run0 :=
  box18909_12_gram114_run0_eq

def box18909_12_gram114 : Tree 12 := .close 30 0x615265326591639121303210219661946493619363523210937565946593649321536352539154712130321071959375659475936593215354915391
private theorem box18909_12_gram114_checked : box18909_12_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram113_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram114_run (by decide +kernel)

private def box18909_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram113_right.bind (run row18909Orientation.signs 32 0x61526532659163912130321021966194649361939253635265912130321021966194649361936352659464936352659465936493635265946493639292535491))).map Grid.toRows)
private def box18909_12_gram115_run0 : Option (Grid 12) := box18909_12_gram115_run0Rows.map Grid.ofRows
private theorem box18909_12_gram115_run0_eq : (box18909_12_gram113_right.bind (run row18909Orientation.signs 32 0x61526532659163912130321021966194649361939253635265912130321021966194649361936352659464936352659465936493635265946493639292535491)) = box18909_12_gram115_run0 := by decide +kernel

private theorem box18909_12_gram115_run : box18909_12_gram113_right.bind (run row18909Orientation.signs 32 0x61526532659163912130321021966194649361939253635265912130321021966194649361936352659464936352659465936493635265946493639292535491) = box18909_12_gram115_run0 :=
  box18909_12_gram115_run0_eq

def box18909_12_gram115 : Tree 12 := .close 32 0x61526532659163912130321021966194649361939253635265912130321021966194649361936352659464936352659465936493635265946493639292535491
private theorem box18909_12_gram115_checked : box18909_12_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram113_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram115_run (by decide +kernel)

def box18909_12_gram113 : Tree 12 := .split 11 0x64936392547163903210925360924391903121303210 5 9 (16189681705828) box18909_12_gram114 box18909_12_gram115
private theorem box18909_12_gram113_checked : box18909_12_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram109_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram113_run box18909_12_gram113_left_eq box18909_12_gram113_right_eq box18909_12_gram114_checked box18909_12_gram115_checked

def box18909_12_gram109 : Tree 12 := .split 10 0x2153213032109253215332104395215354915391 3 9 (-45302075980455) box18909_12_gram110 box18909_12_gram113
private theorem box18909_12_gram109_checked : box18909_12_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram93_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram109_run box18909_12_gram109_left_eq box18909_12_gram109_right_eq box18909_12_gram110_checked box18909_12_gram113_checked

def box18909_12_gram93 : Tree 12 := .split 1 0x9051 1 9 (55829898340168) box18909_12_gram94 box18909_12_gram109
theorem box18909_12_gram93_checked : box18909_12_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram92_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram93_run box18909_12_gram93_left_eq box18909_12_gram93_right_eq box18909_12_gram94_checked box18909_12_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
