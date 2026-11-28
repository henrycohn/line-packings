module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

/-! # Gram checks for row 27919 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram83_left.bind (run row27919Orientation.signs 2 0x85418173))).map Grid.toRows)
private def box27919_13_gram84_run0 : Option (Grid 12) := box27919_13_gram84_run0Rows.map Grid.ofRows
private theorem box27919_13_gram84_run0_eq : (box27919_13_gram83_left.bind (run row27919Orientation.signs 2 0x85418173)) = box27919_13_gram84_run0 := by decide +kernel

private theorem box27919_13_gram84_run : box27919_13_gram83_left.bind (run row27919Orientation.signs 2 0x85418173) = box27919_13_gram84_run0 :=
  box27919_13_gram84_run0_eq

private def box27919_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram84_run0 0 0 1 7 (-82387224324217) false).map Grid.toRows)
private def box27919_13_gram84_left : Option (Grid 12) := box27919_13_gram84_leftRows.map Grid.ofRows
private theorem box27919_13_gram84_left_eq : splitChild? row27919Orientation.signs box27919_13_gram84_run0 0 0 1 7 (-82387224324217) false = box27919_13_gram84_left := by decide +kernel

private def box27919_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram84_run0 0 0 1 7 (-82387224324217) true).map Grid.toRows)
private def box27919_13_gram84_right : Option (Grid 12) := box27919_13_gram84_rightRows.map Grid.ofRows
private theorem box27919_13_gram84_right_eq : splitChild? row27919Orientation.signs box27919_13_gram84_run0 0 0 1 7 (-82387224324217) true = box27919_13_gram84_right := by decide +kernel

private def box27919_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram84_left.bind (run row27919Orientation.signs 2 0x54715371))).map Grid.toRows)
private def box27919_13_gram85_run0 : Option (Grid 12) := box27919_13_gram85_run0Rows.map Grid.ofRows
private theorem box27919_13_gram85_run0_eq : (box27919_13_gram84_left.bind (run row27919Orientation.signs 2 0x54715371)) = box27919_13_gram85_run0 := by decide +kernel

private theorem box27919_13_gram85_run : box27919_13_gram84_left.bind (run row27919Orientation.signs 2 0x54715371) = box27919_13_gram85_run0 :=
  box27919_13_gram85_run0_eq

private def box27919_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram85_run0 0 0 3 7 (55689042631948) false).map Grid.toRows)
private def box27919_13_gram85_left : Option (Grid 12) := box27919_13_gram85_leftRows.map Grid.ofRows
private theorem box27919_13_gram85_left_eq : splitChild? row27919Orientation.signs box27919_13_gram85_run0 0 0 3 7 (55689042631948) false = box27919_13_gram85_left := by decide +kernel

private def box27919_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram85_run0 0 0 3 7 (55689042631948) true).map Grid.toRows)
private def box27919_13_gram85_right : Option (Grid 12) := box27919_13_gram85_rightRows.map Grid.ofRows
private theorem box27919_13_gram85_right_eq : splitChild? row27919Orientation.signs box27919_13_gram85_run0 0 0 3 7 (55689042631948) true = box27919_13_gram85_right := by decide +kernel

private def box27919_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram85_left.bind (run row27919Orientation.signs 19 0x9681b475b375b785618498738573917321739853975361525341403132708573817343717031))).map Grid.toRows)
private def box27919_13_gram86_run0 : Option (Grid 12) := box27919_13_gram86_run0Rows.map Grid.ofRows
private theorem box27919_13_gram86_run0_eq : (box27919_13_gram85_left.bind (run row27919Orientation.signs 19 0x9681b475b375b785618498738573917321739853975361525341403132708573817343717031)) = box27919_13_gram86_run0 := by decide +kernel

private theorem box27919_13_gram86_run : box27919_13_gram85_left.bind (run row27919Orientation.signs 19 0x9681b475b375b785618498738573917321739853975361525341403132708573817343717031) = box27919_13_gram86_run0 :=
  box27919_13_gram86_run0_eq

private def box27919_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram86_run0 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27919_13_gram86_left : Option (Grid 12) := box27919_13_gram86_leftRows.map Grid.ofRows
private theorem box27919_13_gram86_left_eq : splitChild? row27919Orientation.signs box27919_13_gram86_run0 0 0 1 7 (-87857717546406) false = box27919_13_gram86_left := by decide +kernel

private def box27919_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram86_run0 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27919_13_gram86_right : Option (Grid 12) := box27919_13_gram86_rightRows.map Grid.ofRows
private theorem box27919_13_gram86_right_eq : splitChild? row27919Orientation.signs box27919_13_gram86_run0 0 0 1 7 (-87857717546406) true = box27919_13_gram86_right := by decide +kernel

private def box27919_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram86_left.bind (run row27919Orientation.signs 32 0xa592a5323271a251a540213092a532a5a395a295a095a574a174a793a5939253a062a352a39160b992a6a295b084a574a274a174908398739673527391735073975392537632a7918471534142314031327063b9b387a19463845273917381732173807397539453768184715471537143717031))).map Grid.toRows)
private def box27919_13_gram87_run0 : Option (Grid 12) := box27919_13_gram87_run0Rows.map Grid.ofRows
private theorem box27919_13_gram87_run0_eq : (box27919_13_gram86_left.bind (run row27919Orientation.signs 32 0xa592a5323271a251a540213092a532a5a395a295a095a574a174a793a5939253a062a352a39160b992a6a295b084a574a274a174908398739673527391735073975392537632a7918471534142314031327063b9b387a19463845273917381732173807397539453768184715471537143717031)) = box27919_13_gram87_run0 := by decide +kernel

private def box27919_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram87_run0.bind (run row27919Orientation.signs 26 0xa592a5323271a251a540213092a532a5a395a295a095a574a174a793a5939253a062a352a39160b992a6a295b084a574a274a174))).map Grid.toRows)
private def box27919_13_gram87_run32 : Option (Grid 12) := box27919_13_gram87_run32Rows.map Grid.ofRows
private theorem box27919_13_gram87_run32_eq : (box27919_13_gram87_run0.bind (run row27919Orientation.signs 26 0xa592a5323271a251a540213092a532a5a395a295a095a574a174a793a5939253a062a352a39160b992a6a295b084a574a274a174)) = box27919_13_gram87_run32 := by decide +kernel

private theorem box27919_13_gram87_run : box27919_13_gram86_left.bind (run row27919Orientation.signs 58 0xa592a5323271a251a540213092a532a5a395a295a095a574a174a793a5939253a062a352a39160b992a6a295b084a574a274a174908398739673527391735073975392537632a7918471534142314031327063b9b387a19463845273917381732173807397539453768184715471537143717031) = box27919_13_gram87_run32 :=
  run_from_eq row27919Orientation.signs 32 26 0xa592a5323271a251a540213092a532a5a395a295a095a574a174a793a5939253a062a352a39160b992a6a295b084a574a274a174908398739673527391735073975392537632a7918471534142314031327063b9b387a19463845273917381732173807397539453768184715471537143717031 box27919_13_gram87_run0_eq (box27919_13_gram87_run32_eq)

def box27919_13_gram87 : Tree 12 := .close 58 0xa592a5323271a251a540213092a532a5a395a295a095a574a174a793a5939253a062a352a39160b992a6a295b084a574a274a174908398739673527391735073975392537632a7918471534142314031327063b9b387a19463845273917381732173807397539453768184715471537143717031
private theorem box27919_13_gram87_checked : box27919_13_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram87_run (by decide +kernel)

private def box27919_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram86_right.bind (run row27919Orientation.signs 32 0xa354a593a352a291a54092a5a395a295a095a574a174a793a5939253a062a352a29160b992b6b285b084a574a274a174908398739673857352739173217350739753925360b263727632a7917681847182715341423140313270b25063b9b387b785b475a1946384b0848573527391738173807350739753945384715471537143717031))).map Grid.toRows)
private def box27919_13_gram88_run0 : Option (Grid 12) := box27919_13_gram88_run0Rows.map Grid.ofRows
private theorem box27919_13_gram88_run0_eq : (box27919_13_gram86_right.bind (run row27919Orientation.signs 32 0xa354a593a352a291a54092a5a395a295a095a574a174a793a5939253a062a352a29160b992b6b285b084a574a274a174908398739673857352739173217350739753925360b263727632a7917681847182715341423140313270b25063b9b387b785b475a1946384b0848573527391738173807350739753945384715471537143717031)) = box27919_13_gram88_run0 := by decide +kernel

private def box27919_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram88_run0.bind (run row27919Orientation.signs 32 0xa354a593a352a291a54092a5a395a295a095a574a174a793a5939253a062a352a29160b992b6b285b084a574a274a1749083987396738573527391732173507397539253))).map Grid.toRows)
private def box27919_13_gram88_run32 : Option (Grid 12) := box27919_13_gram88_run32Rows.map Grid.ofRows
private theorem box27919_13_gram88_run32_eq : (box27919_13_gram88_run0.bind (run row27919Orientation.signs 32 0xa354a593a352a291a54092a5a395a295a095a574a174a793a5939253a062a352a29160b992b6b285b084a574a274a1749083987396738573527391732173507397539253)) = box27919_13_gram88_run32 := by decide +kernel

private def box27919_13_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram88_run32.bind (run row27919Orientation.signs 2 0xa354a593))).map Grid.toRows)
private def box27919_13_gram88_run64 : Option (Grid 12) := box27919_13_gram88_run64Rows.map Grid.ofRows
private theorem box27919_13_gram88_run64_eq : (box27919_13_gram88_run32.bind (run row27919Orientation.signs 2 0xa354a593)) = box27919_13_gram88_run64 := by decide +kernel

private theorem box27919_13_gram88_run : box27919_13_gram86_right.bind (run row27919Orientation.signs 66 0xa354a593a352a291a54092a5a395a295a095a574a174a793a5939253a062a352a29160b992b6b285b084a574a274a174908398739673857352739173217350739753925360b263727632a7917681847182715341423140313270b25063b9b387b785b475a1946384b0848573527391738173807350739753945384715471537143717031) = box27919_13_gram88_run64 :=
  run_from_eq row27919Orientation.signs 32 34 0xa354a593a352a291a54092a5a395a295a095a574a174a793a5939253a062a352a29160b992b6b285b084a574a274a174908398739673857352739173217350739753925360b263727632a7917681847182715341423140313270b25063b9b387b785b475a1946384b0848573527391738173807350739753945384715471537143717031 box27919_13_gram88_run0_eq (run_from_eq row27919Orientation.signs 32 2 0xa354a593a352a291a54092a5a395a295a095a574a174a793a5939253a062a352a29160b992b6b285b084a574a274a1749083987396738573527391732173507397539253 box27919_13_gram88_run32_eq (box27919_13_gram88_run64_eq))

def box27919_13_gram88 : Tree 12 := .close 66 0xa354a593a352a291a54092a5a395a295a095a574a174a793a5939253a062a352a29160b992b6b285b084a574a274a174908398739673857352739173217350739753925360b263727632a7917681847182715341423140313270b25063b9b387b785b475a1946384b0848573527391738173807350739753945384715471537143717031
private theorem box27919_13_gram88_checked : box27919_13_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram88_run (by decide +kernel)

def box27919_13_gram86 : Tree 12 := .split 19 0x9681b475b375b785618498738573917321739853975361525341403132708573817343717031 1 7 (-87857717546406) box27919_13_gram87 box27919_13_gram88
private theorem box27919_13_gram86_checked : box27919_13_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram86_run box27919_13_gram86_left_eq box27919_13_gram86_right_eq box27919_13_gram87_checked box27919_13_gram88_checked

private def box27919_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram85_right.bind (run row27919Orientation.signs 3 0x217332707031))).map Grid.toRows)
private def box27919_13_gram89_run0 : Option (Grid 12) := box27919_13_gram89_run0Rows.map Grid.ofRows
private theorem box27919_13_gram89_run0_eq : (box27919_13_gram85_right.bind (run row27919Orientation.signs 3 0x217332707031)) = box27919_13_gram89_run0 := by decide +kernel

private theorem box27919_13_gram89_run : box27919_13_gram85_right.bind (run row27919Orientation.signs 3 0x217332707031) = box27919_13_gram89_run0 :=
  box27919_13_gram89_run0_eq

private def box27919_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram89_run0 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27919_13_gram89_left : Option (Grid 12) := box27919_13_gram89_leftRows.map Grid.ofRows
private theorem box27919_13_gram89_left_eq : splitChild? row27919Orientation.signs box27919_13_gram89_run0 0 0 1 7 (-87857717546406) false = box27919_13_gram89_left := by decide +kernel

private def box27919_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram89_run0 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27919_13_gram89_right : Option (Grid 12) := box27919_13_gram89_rightRows.map Grid.ofRows
private theorem box27919_13_gram89_right_eq : splitChild? row27919Orientation.signs box27919_13_gram89_run0 0 0 1 7 (-87857717546406) true = box27919_13_gram89_right := by decide +kernel

private def box27919_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram89_left.bind (run row27919Orientation.signs 31 0xa354a593a352a395a295a574a793a593a352a291a574a274a1745273217397539253a791534142313270a194527391739753945354715371437132717031))).map Grid.toRows)
private def box27919_13_gram90_run0 : Option (Grid 12) := box27919_13_gram90_run0Rows.map Grid.ofRows
private theorem box27919_13_gram90_run0_eq : (box27919_13_gram89_left.bind (run row27919Orientation.signs 31 0xa354a593a352a395a295a574a793a593a352a291a574a274a1745273217397539253a791534142313270a194527391739753945354715371437132717031)) = box27919_13_gram90_run0 := by decide +kernel

private theorem box27919_13_gram90_run : box27919_13_gram89_left.bind (run row27919Orientation.signs 31 0xa354a593a352a395a295a574a793a593a352a291a574a274a1745273217397539253a791534142313270a194527391739753945354715371437132717031) = box27919_13_gram90_run0 :=
  box27919_13_gram90_run0_eq

def box27919_13_gram90 : Tree 12 := .close 31 0xa354a593a352a395a295a574a793a593a352a291a574a274a1745273217397539253a791534142313270a194527391739753945354715371437132717031
private theorem box27919_13_gram90_checked : box27919_13_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram90_run (by decide +kernel)

private def box27919_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram89_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a274a174a754a793a593a753a543a352a395a295a574a274a793a5939253a352a574a27452732173a791534142313270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_13_gram91_run0 : Option (Grid 12) := box27919_13_gram91_run0Rows.map Grid.ofRows
private theorem box27919_13_gram91_run0_eq : (box27919_13_gram89_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a274a174a754a793a593a753a543a352a395a295a574a274a793a5939253a352a574a27452732173a791534142313270a1949173975394535471537143717031)) = box27919_13_gram91_run0 := by decide +kernel

private def box27919_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram91_run0.bind (run row27919Orientation.signs 6 0x321021a992a532a5a395a574))).map Grid.toRows)
private def box27919_13_gram91_run32 : Option (Grid 12) := box27919_13_gram91_run32Rows.map Grid.ofRows
private theorem box27919_13_gram91_run32_eq : (box27919_13_gram91_run0.bind (run row27919Orientation.signs 6 0x321021a992a532a5a395a574)) = box27919_13_gram91_run32 := by decide +kernel

private theorem box27919_13_gram91_run : box27919_13_gram89_right.bind (run row27919Orientation.signs 38 0x321021a992a532a5a395a574a274a174a754a793a593a753a543a352a395a295a574a274a793a5939253a352a574a27452732173a791534142313270a1949173975394535471537143717031) = box27919_13_gram91_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0x321021a992a532a5a395a574a274a174a754a793a593a753a543a352a395a295a574a274a793a5939253a352a574a27452732173a791534142313270a1949173975394535471537143717031 box27919_13_gram91_run0_eq (box27919_13_gram91_run32_eq)

def box27919_13_gram91 : Tree 12 := .close 38 0x321021a992a532a5a395a574a274a174a754a793a593a753a543a352a395a295a574a274a793a5939253a352a574a27452732173a791534142313270a1949173975394535471537143717031
private theorem box27919_13_gram91_checked : box27919_13_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram91_run (by decide +kernel)

def box27919_13_gram89 : Tree 12 := .split 3 0x217332707031 1 7 (-87857717546406) box27919_13_gram90 box27919_13_gram91
private theorem box27919_13_gram89_checked : box27919_13_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram89_run box27919_13_gram89_left_eq box27919_13_gram89_right_eq box27919_13_gram90_checked box27919_13_gram91_checked

def box27919_13_gram85 : Tree 12 := .split 2 0x54715371 3 7 (55689042631948) box27919_13_gram86 box27919_13_gram89
private theorem box27919_13_gram85_checked : box27919_13_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram85_run box27919_13_gram85_left_eq box27919_13_gram85_right_eq box27919_13_gram86_checked box27919_13_gram89_checked

private def box27919_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram84_right.bind (run row27919Orientation.signs 7 0x9853615285738471534143717031))).map Grid.toRows)
private def box27919_13_gram92_run0 : Option (Grid 12) := box27919_13_gram92_run0Rows.map Grid.ofRows
private theorem box27919_13_gram92_run0_eq : (box27919_13_gram84_right.bind (run row27919Orientation.signs 7 0x9853615285738471534143717031)) = box27919_13_gram92_run0 := by decide +kernel

private theorem box27919_13_gram92_run : box27919_13_gram84_right.bind (run row27919Orientation.signs 7 0x9853615285738471534143717031) = box27919_13_gram92_run0 :=
  box27919_13_gram92_run0_eq

private def box27919_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram92_run0 0 0 3 7 (55689042631948) false).map Grid.toRows)
private def box27919_13_gram92_left : Option (Grid 12) := box27919_13_gram92_leftRows.map Grid.ofRows
private theorem box27919_13_gram92_left_eq : splitChild? row27919Orientation.signs box27919_13_gram92_run0 0 0 3 7 (55689042631948) false = box27919_13_gram92_left := by decide +kernel

private def box27919_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram92_run0 0 0 3 7 (55689042631948) true).map Grid.toRows)
private def box27919_13_gram92_right : Option (Grid 12) := box27919_13_gram92_rightRows.map Grid.ofRows
private theorem box27919_13_gram92_right_eq : splitChild? row27919Orientation.signs box27919_13_gram92_run0 0 0 3 7 (55689042631948) true = box27919_13_gram92_right := by decide +kernel

private def box27919_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram92_left.bind (run row27919Orientation.signs 32 0x63977632639776326370639760b276326397b084b273763263b9b475b375b175967360527632768163b9b387b785b3758573975363726152968176818471534140313270b78561848573527391738173807350739753437170313270))).map Grid.toRows)
private def box27919_13_gram93_run0 : Option (Grid 12) := box27919_13_gram93_run0Rows.map Grid.ofRows
private theorem box27919_13_gram93_run0_eq : (box27919_13_gram92_left.bind (run row27919Orientation.signs 32 0x63977632639776326370639760b276326397b084b273763263b9b475b375b175967360527632768163b9b387b785b3758573975363726152968176818471534140313270b78561848573527391738173807350739753437170313270)) = box27919_13_gram93_run0 := by decide +kernel

private def box27919_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram93_run0.bind (run row27919Orientation.signs 14 0x63977632639776326370639760b276326397b084b273763263b9b475))).map Grid.toRows)
private def box27919_13_gram93_run32 : Option (Grid 12) := box27919_13_gram93_run32Rows.map Grid.ofRows
private theorem box27919_13_gram93_run32_eq : (box27919_13_gram93_run0.bind (run row27919Orientation.signs 14 0x63977632639776326370639760b276326397b084b273763263b9b475)) = box27919_13_gram93_run32 := by decide +kernel

private theorem box27919_13_gram93_run : box27919_13_gram92_left.bind (run row27919Orientation.signs 46 0x63977632639776326370639760b276326397b084b273763263b9b475b375b175967360527632768163b9b387b785b3758573975363726152968176818471534140313270b78561848573527391738173807350739753437170313270) = box27919_13_gram93_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x63977632639776326370639760b276326397b084b273763263b9b475b375b175967360527632768163b9b387b785b3758573975363726152968176818471534140313270b78561848573527391738173807350739753437170313270 box27919_13_gram93_run0_eq (box27919_13_gram93_run32_eq)

private def box27919_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram93_run32 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27919_13_gram93_left : Option (Grid 12) := box27919_13_gram93_leftRows.map Grid.ofRows
private theorem box27919_13_gram93_left_eq : splitChild? row27919Orientation.signs box27919_13_gram93_run32 0 0 1 7 (-76916731102028) false = box27919_13_gram93_left := by decide +kernel

private def box27919_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram93_run32 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27919_13_gram93_right : Option (Grid 12) := box27919_13_gram93_rightRows.map Grid.ofRows
private theorem box27919_13_gram93_right_eq : splitChild? row27919Orientation.signs box27919_13_gram93_run32 0 0 1 7 (-76916731102028) true = box27919_13_gram93_right := by decide +kernel

private def box27919_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram93_left.bind (run row27919Orientation.signs 32 0x953292a15271327121309120321021a992a532a5a395a574a174a764a793a5939173a253a543a592a192a3529732763264816370639792a6a395a295a574a764a7939673617360b2a3527632a29164816370b250639792a6a276b084a574a174a764a79396736173925360b2a352763264816370b2506397a276b475b084a5749083987352739173617321735073975360b27632a791b78184715341403163703270b2506397b785b475a194b084857391738173807360735073975394537632b78184715471537143717031))).map Grid.toRows)
private def box27919_13_gram94_run0 : Option (Grid 12) := box27919_13_gram94_run0Rows.map Grid.ofRows
private theorem box27919_13_gram94_run0_eq : (box27919_13_gram93_left.bind (run row27919Orientation.signs 32 0x953292a15271327121309120321021a992a532a5a395a574a174a764a793a5939173a253a543a592a192a3529732763264816370639792a6a395a295a574a764a7939673617360b2a3527632a29164816370b250639792a6a276b084a574a174a764a79396736173925360b2a352763264816370b2506397a276b475b084a5749083987352739173617321735073975360b27632a791b78184715341403163703270b2506397b785b475a194b084857391738173807360735073975394537632b78184715471537143717031)) = box27919_13_gram94_run0 := by decide +kernel

private def box27919_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram94_run0.bind (run row27919Orientation.signs 32 0x953292a15271327121309120321021a992a532a5a395a574a174a764a793a5939173a253a543a592a192a3529732763264816370639792a6a395a295a574a764a7939673617360b2a3527632a29164816370b250639792a6a276b084a574a174a764a79396736173925360b2a352763264816370b2506397a276b475b084a574908398735273917361732173))).map Grid.toRows)
private def box27919_13_gram94_run32 : Option (Grid 12) := box27919_13_gram94_run32Rows.map Grid.ofRows
private theorem box27919_13_gram94_run32_eq : (box27919_13_gram94_run0.bind (run row27919Orientation.signs 32 0x953292a15271327121309120321021a992a532a5a395a574a174a764a793a5939173a253a543a592a192a3529732763264816370639792a6a395a295a574a764a7939673617360b2a3527632a29164816370b250639792a6a276b084a574a174a764a79396736173925360b2a352763264816370b2506397a276b475b084a574908398735273917361732173)) = box27919_13_gram94_run32 := by decide +kernel

private def box27919_13_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram94_run32.bind (run row27919Orientation.signs 32 0x953292a15271327121309120321021a992a532a5a395a574a174a764a793a5939173a253a543a592a192a3529732763264816370639792a6a395a295a574a764a7939673617360b2a3527632))).map Grid.toRows)
private def box27919_13_gram94_run64 : Option (Grid 12) := box27919_13_gram94_run64Rows.map Grid.ofRows
private theorem box27919_13_gram94_run64_eq : (box27919_13_gram94_run32.bind (run row27919Orientation.signs 32 0x953292a15271327121309120321021a992a532a5a395a574a174a764a793a5939173a253a543a592a192a3529732763264816370639792a6a395a295a574a764a7939673617360b2a3527632)) = box27919_13_gram94_run64 := by decide +kernel

private def box27919_13_gram94_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram94_run64.bind (run row27919Orientation.signs 6 0x953292a15271327121309120))).map Grid.toRows)
private def box27919_13_gram94_run96 : Option (Grid 12) := box27919_13_gram94_run96Rows.map Grid.ofRows
private theorem box27919_13_gram94_run96_eq : (box27919_13_gram94_run64.bind (run row27919Orientation.signs 6 0x953292a15271327121309120)) = box27919_13_gram94_run96 := by decide +kernel

private theorem box27919_13_gram94_run : box27919_13_gram93_left.bind (run row27919Orientation.signs 102 0x953292a15271327121309120321021a992a532a5a395a574a174a764a793a5939173a253a543a592a192a3529732763264816370639792a6a395a295a574a764a7939673617360b2a3527632a29164816370b250639792a6a276b084a574a174a764a79396736173925360b2a352763264816370b2506397a276b475b084a5749083987352739173617321735073975360b27632a791b78184715341403163703270b2506397b785b475a194b084857391738173807360735073975394537632b78184715471537143717031) = box27919_13_gram94_run96 :=
  run_from_eq row27919Orientation.signs 32 70 0x953292a15271327121309120321021a992a532a5a395a574a174a764a793a5939173a253a543a592a192a3529732763264816370639792a6a395a295a574a764a7939673617360b2a3527632a29164816370b250639792a6a276b084a574a174a764a79396736173925360b2a352763264816370b2506397a276b475b084a5749083987352739173617321735073975360b27632a791b78184715341403163703270b2506397b785b475a194b084857391738173807360735073975394537632b78184715471537143717031 box27919_13_gram94_run0_eq (run_from_eq row27919Orientation.signs 32 38 0x953292a15271327121309120321021a992a532a5a395a574a174a764a793a5939173a253a543a592a192a3529732763264816370639792a6a395a295a574a764a7939673617360b2a3527632a29164816370b250639792a6a276b084a574a174a764a79396736173925360b2a352763264816370b2506397a276b475b084a574908398735273917361732173 box27919_13_gram94_run32_eq (run_from_eq row27919Orientation.signs 32 6 0x953292a15271327121309120321021a992a532a5a395a574a174a764a793a5939173a253a543a592a192a3529732763264816370639792a6a395a295a574a764a7939673617360b2a3527632 box27919_13_gram94_run64_eq (box27919_13_gram94_run96_eq)))

def box27919_13_gram94 : Tree 12 := .close 102 0x953292a15271327121309120321021a992a532a5a395a574a174a764a793a5939173a253a543a592a192a3529732763264816370639792a6a395a295a574a764a7939673617360b2a3527632a29164816370b250639792a6a276b084a574a174a764a79396736173925360b2a352763264816370b2506397a276b475b084a5749083987352739173617321735073975360b27632a791b78184715341403163703270b2506397b785b475a194b084857391738173807360735073975394537632b78184715471537143717031
private theorem box27919_13_gram94_checked : box27919_13_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram94_run (by decide +kernel)

private def box27919_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram93_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a754a5939173a753a253a543a592a352973292a6a395a295a574a764a79396739253a3527632a29164716370639792a6a276a194a574967352739173617321739753945392537632a791534163703270a19461845273917394535471537143717031))).map Grid.toRows)
private def box27919_13_gram95_run0 : Option (Grid 12) := box27919_13_gram95_run0Rows.map Grid.ofRows
private theorem box27919_13_gram95_run0_eq : (box27919_13_gram93_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a754a5939173a753a253a543a592a352973292a6a395a295a574a764a79396739253a3527632a29164716370639792a6a276a194a574967352739173617321739753945392537632a791534163703270a19461845273917394535471537143717031)) = box27919_13_gram95_run0 := by decide +kernel

private def box27919_13_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram95_run0.bind (run row27919Orientation.signs 24 0x321021a992a532a5a395a574a174a754a5939173a753a253a543a592a352973292a6a395a295a574a764a79396739253))).map Grid.toRows)
private def box27919_13_gram95_run32 : Option (Grid 12) := box27919_13_gram95_run32Rows.map Grid.ofRows
private theorem box27919_13_gram95_run32_eq : (box27919_13_gram95_run0.bind (run row27919Orientation.signs 24 0x321021a992a532a5a395a574a174a754a5939173a753a253a543a592a352973292a6a395a295a574a764a79396739253)) = box27919_13_gram95_run32 := by decide +kernel

private theorem box27919_13_gram95_run : box27919_13_gram93_right.bind (run row27919Orientation.signs 56 0x321021a992a532a5a395a574a174a754a5939173a753a253a543a592a352973292a6a395a295a574a764a79396739253a3527632a29164716370639792a6a276a194a574967352739173617321739753945392537632a791534163703270a19461845273917394535471537143717031) = box27919_13_gram95_run32 :=
  run_from_eq row27919Orientation.signs 32 24 0x321021a992a532a5a395a574a174a754a5939173a753a253a543a592a352973292a6a395a295a574a764a79396739253a3527632a29164716370639792a6a276a194a574967352739173617321739753945392537632a791534163703270a19461845273917394535471537143717031 box27919_13_gram95_run0_eq (box27919_13_gram95_run32_eq)

def box27919_13_gram95 : Tree 12 := .close 56 0x321021a992a532a5a395a574a174a754a5939173a753a253a543a592a352973292a6a395a295a574a764a79396739253a3527632a29164716370639792a6a276a194a574967352739173617321739753945392537632a791534163703270a19461845273917394535471537143717031
private theorem box27919_13_gram95_checked : box27919_13_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram95_run (by decide +kernel)

def box27919_13_gram93 : Tree 12 := .split 46 0x63977632639776326370639760b276326397b084b273763263b9b475b375b175967360527632768163b9b387b785b3758573975363726152968176818471534140313270b78561848573527391738173807350739753437170313270 1 7 (-76916731102028) box27919_13_gram94 box27919_13_gram95
private theorem box27919_13_gram93_checked : box27919_13_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram92_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram93_run box27919_13_gram93_left_eq box27919_13_gram93_right_eq box27919_13_gram94_checked box27919_13_gram95_checked

private def box27919_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram92_right.bind (run row27919Orientation.signs 13 0x9681b37561849873917321739853975384713270b78585738173))).map Grid.toRows)
private def box27919_13_gram96_run0 : Option (Grid 12) := box27919_13_gram96_run0Rows.map Grid.ofRows
private theorem box27919_13_gram96_run0_eq : (box27919_13_gram92_right.bind (run row27919Orientation.signs 13 0x9681b37561849873917321739853975384713270b78585738173)) = box27919_13_gram96_run0 := by decide +kernel

private theorem box27919_13_gram96_run : box27919_13_gram92_right.bind (run row27919Orientation.signs 13 0x9681b37561849873917321739853975384713270b78585738173) = box27919_13_gram96_run0 :=
  box27919_13_gram96_run0_eq

private def box27919_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram96_run0 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27919_13_gram96_left : Option (Grid 12) := box27919_13_gram96_leftRows.map Grid.ofRows
private theorem box27919_13_gram96_left_eq : splitChild? row27919Orientation.signs box27919_13_gram96_run0 0 0 1 7 (-76916731102028) false = box27919_13_gram96_left := by decide +kernel

private def box27919_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram96_run0 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27919_13_gram96_right : Option (Grid 12) := box27919_13_gram96_rightRows.map Grid.ofRows
private theorem box27919_13_gram96_right_eq : splitChild? row27919Orientation.signs box27919_13_gram96_run0 0 0 1 7 (-76916731102028) true = box27919_13_gram96_right := by decide +kernel

private def box27919_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram96_left.bind (run row27919Orientation.signs 32 0x6397763263977632639776326397b4757632b7816397b1757632a79163b9b387b785a1949673857352739173607397539453637276328471827153414031327063b9b3878173637260727681547143717031))).map Grid.toRows)
private def box27919_13_gram97_run0 : Option (Grid 12) := box27919_13_gram97_run0Rows.map Grid.ofRows
private theorem box27919_13_gram97_run0_eq : (box27919_13_gram96_left.bind (run row27919Orientation.signs 32 0x6397763263977632639776326397b4757632b7816397b1757632a79163b9b387b785a1949673857352739173607397539453637276328471827153414031327063b9b3878173637260727681547143717031)) = box27919_13_gram97_run0 := by decide +kernel

private def box27919_13_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram97_run0.bind (run row27919Orientation.signs 9 0x6397763263977632639776326397b4757632))).map Grid.toRows)
private def box27919_13_gram97_run32 : Option (Grid 12) := box27919_13_gram97_run32Rows.map Grid.ofRows
private theorem box27919_13_gram97_run32_eq : (box27919_13_gram97_run0.bind (run row27919Orientation.signs 9 0x6397763263977632639776326397b4757632)) = box27919_13_gram97_run32 := by decide +kernel

private theorem box27919_13_gram97_run : box27919_13_gram96_left.bind (run row27919Orientation.signs 41 0x6397763263977632639776326397b4757632b7816397b1757632a79163b9b387b785a1949673857352739173607397539453637276328471827153414031327063b9b3878173637260727681547143717031) = box27919_13_gram97_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0x6397763263977632639776326397b4757632b7816397b1757632a79163b9b387b785a1949673857352739173607397539453637276328471827153414031327063b9b3878173637260727681547143717031 box27919_13_gram97_run0_eq (box27919_13_gram97_run32_eq)

private def box27919_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram97_run32 0 0 3 7 (58489717684910) false).map Grid.toRows)
private def box27919_13_gram97_left : Option (Grid 12) := box27919_13_gram97_leftRows.map Grid.ofRows
private theorem box27919_13_gram97_left_eq : splitChild? row27919Orientation.signs box27919_13_gram97_run32 0 0 3 7 (58489717684910) false = box27919_13_gram97_left := by decide +kernel

private def box27919_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram97_run32 0 0 3 7 (58489717684910) true).map Grid.toRows)
private def box27919_13_gram97_right : Option (Grid 12) := box27919_13_gram97_rightRows.map Grid.ofRows
private theorem box27919_13_gram97_right_eq : splitChild? row27919Orientation.signs box27919_13_gram97_run32 0 0 3 7 (58489717684910) true = box27919_13_gram97_right := by decide +kernel

private def box27919_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram97_left.bind (run row27919Orientation.signs 32 0x42a992a5a295a574a764a793a593957397539253a3529732763264819471423195b094b0a5906370972063b992a6a295b475b375b084a574a274a764967352736173217360b2a0627632a791a291648184714231403163703270b45063b960b9b387508792a6a276b785b285a194b084908398739673857391738173617321738073507397539453925360727632537143717031))).map Grid.toRows)
private def box27919_13_gram98_run0 : Option (Grid 12) := box27919_13_gram98_run0Rows.map Grid.ofRows
private theorem box27919_13_gram98_run0_eq : (box27919_13_gram97_left.bind (run row27919Orientation.signs 32 0x42a992a5a295a574a764a793a593957397539253a3529732763264819471423195b094b0a5906370972063b992a6a295b475b375b084a574a274a764967352736173217360b2a0627632a791a291648184714231403163703270b45063b960b9b387508792a6a276b785b285a194b084908398739673857391738173617321738073507397539453925360727632537143717031)) = box27919_13_gram98_run0 := by decide +kernel

private def box27919_13_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram98_run0.bind (run row27919Orientation.signs 32 0x42a992a5a295a574a764a793a593957397539253a3529732763264819471423195b094b0a5906370972063b992a6a295b475b375b084a574a274a764967352736173217360b2a0627632a791a291648184714231))).map Grid.toRows)
private def box27919_13_gram98_run32 : Option (Grid 12) := box27919_13_gram98_run32Rows.map Grid.ofRows
private theorem box27919_13_gram98_run32_eq : (box27919_13_gram98_run0.bind (run row27919Orientation.signs 32 0x42a992a5a295a574a764a793a593957397539253a3529732763264819471423195b094b0a5906370972063b992a6a295b475b375b084a574a274a764967352736173217360b2a0627632a791a291648184714231)) = box27919_13_gram98_run32 := by decide +kernel

private def box27919_13_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram98_run32.bind (run row27919Orientation.signs 10 0x42a992a5a295a574a764a793a593957397539253))).map Grid.toRows)
private def box27919_13_gram98_run64 : Option (Grid 12) := box27919_13_gram98_run64Rows.map Grid.ofRows
private theorem box27919_13_gram98_run64_eq : (box27919_13_gram98_run32.bind (run row27919Orientation.signs 10 0x42a992a5a295a574a764a793a593957397539253)) = box27919_13_gram98_run64 := by decide +kernel

private theorem box27919_13_gram98_run : box27919_13_gram97_left.bind (run row27919Orientation.signs 74 0x42a992a5a295a574a764a793a593957397539253a3529732763264819471423195b094b0a5906370972063b992a6a295b475b375b084a574a274a764967352736173217360b2a0627632a791a291648184714231403163703270b45063b960b9b387508792a6a276b785b285a194b084908398739673857391738173617321738073507397539453925360727632537143717031) = box27919_13_gram98_run64 :=
  run_from_eq row27919Orientation.signs 32 42 0x42a992a5a295a574a764a793a593957397539253a3529732763264819471423195b094b0a5906370972063b992a6a295b475b375b084a574a274a764967352736173217360b2a0627632a791a291648184714231403163703270b45063b960b9b387508792a6a276b785b285a194b084908398739673857391738173617321738073507397539453925360727632537143717031 box27919_13_gram98_run0_eq (run_from_eq row27919Orientation.signs 32 10 0x42a992a5a295a574a764a793a593957397539253a3529732763264819471423195b094b0a5906370972063b992a6a295b475b375b084a574a274a764967352736173217360b2a0627632a791a291648184714231 box27919_13_gram98_run32_eq (box27919_13_gram98_run64_eq))

def box27919_13_gram98 : Tree 12 := .close 74 0x42a992a5a295a574a764a793a593957397539253a3529732763264819471423195b094b0a5906370972063b992a6a295b475b375b084a574a274a764967352736173217360b2a0627632a791a291648184714231403163703270b45063b960b9b387508792a6a276b785b285a194b084908398739673857391738173617321738073507397539453925360727632537143717031
private theorem box27919_13_gram98_checked : box27919_13_gram98.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram97_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram98_run (by decide +kernel)

private def box27919_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram97_right.bind (run row27919Orientation.signs 32 0xa592a532a291a521213021a992a532a5a395a295a574a174a764a793a593917397539253a3527632a291648195b0a5906370972063b992a6a295b375b084a574a274a174a7649673527361732173925360b2a0627632a791a291648184714231403163703270b45063b960b9b387508792a6a276b785b285b375a194b084908398739673857352739173817361732173807350739753945392536072763253714371703163703270))).map Grid.toRows)
private def box27919_13_gram99_run0 : Option (Grid 12) := box27919_13_gram99_run0Rows.map Grid.ofRows
private theorem box27919_13_gram99_run0_eq : (box27919_13_gram97_right.bind (run row27919Orientation.signs 32 0xa592a532a291a521213021a992a532a5a395a295a574a174a764a793a593917397539253a3527632a291648195b0a5906370972063b992a6a295b375b084a574a274a174a7649673527361732173925360b2a0627632a791a291648184714231403163703270b45063b960b9b387508792a6a276b785b285b375a194b084908398739673857352739173817361732173807350739753945392536072763253714371703163703270)) = box27919_13_gram99_run0 := by decide +kernel

private def box27919_13_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram99_run0.bind (run row27919Orientation.signs 32 0xa592a532a291a521213021a992a532a5a395a295a574a174a764a793a593917397539253a3527632a291648195b0a5906370972063b992a6a295b375b084a574a274a174a7649673527361732173925360b2a0627632a791a291648184714231403163703270b450))).map Grid.toRows)
private def box27919_13_gram99_run32 : Option (Grid 12) := box27919_13_gram99_run32Rows.map Grid.ofRows
private theorem box27919_13_gram99_run32_eq : (box27919_13_gram99_run0.bind (run row27919Orientation.signs 32 0xa592a532a291a521213021a992a532a5a395a295a574a174a764a793a593917397539253a3527632a291648195b0a5906370972063b992a6a295b375b084a574a274a174a7649673527361732173925360b2a0627632a791a291648184714231403163703270b450)) = box27919_13_gram99_run32 := by decide +kernel

private def box27919_13_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram99_run32.bind (run row27919Orientation.signs 20 0xa592a532a291a521213021a992a532a5a395a295a574a174a764a793a593917397539253a3527632))).map Grid.toRows)
private def box27919_13_gram99_run64 : Option (Grid 12) := box27919_13_gram99_run64Rows.map Grid.ofRows
private theorem box27919_13_gram99_run64_eq : (box27919_13_gram99_run32.bind (run row27919Orientation.signs 20 0xa592a532a291a521213021a992a532a5a395a295a574a174a764a793a593917397539253a3527632)) = box27919_13_gram99_run64 := by decide +kernel

private theorem box27919_13_gram99_run : box27919_13_gram97_right.bind (run row27919Orientation.signs 84 0xa592a532a291a521213021a992a532a5a395a295a574a174a764a793a593917397539253a3527632a291648195b0a5906370972063b992a6a295b375b084a574a274a174a7649673527361732173925360b2a0627632a791a291648184714231403163703270b45063b960b9b387508792a6a276b785b285b375a194b084908398739673857352739173817361732173807350739753945392536072763253714371703163703270) = box27919_13_gram99_run64 :=
  run_from_eq row27919Orientation.signs 32 52 0xa592a532a291a521213021a992a532a5a395a295a574a174a764a793a593917397539253a3527632a291648195b0a5906370972063b992a6a295b375b084a574a274a174a7649673527361732173925360b2a0627632a791a291648184714231403163703270b45063b960b9b387508792a6a276b785b285b375a194b084908398739673857352739173817361732173807350739753945392536072763253714371703163703270 box27919_13_gram99_run0_eq (run_from_eq row27919Orientation.signs 32 20 0xa592a532a291a521213021a992a532a5a395a295a574a174a764a793a593917397539253a3527632a291648195b0a5906370972063b992a6a295b375b084a574a274a174a7649673527361732173925360b2a0627632a791a291648184714231403163703270b450 box27919_13_gram99_run32_eq (box27919_13_gram99_run64_eq))

def box27919_13_gram99 : Tree 12 := .close 84 0xa592a532a291a521213021a992a532a5a395a295a574a174a764a793a593917397539253a3527632a291648195b0a5906370972063b992a6a295b375b084a574a274a174a7649673527361732173925360b2a0627632a791a291648184714231403163703270b45063b960b9b387508792a6a276b785b285b375a194b084908398739673857352739173817361732173807350739753945392536072763253714371703163703270
private theorem box27919_13_gram99_checked : box27919_13_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram97_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram99_run (by decide +kernel)

def box27919_13_gram97 : Tree 12 := .split 41 0x6397763263977632639776326397b4757632b7816397b1757632a79163b9b387b785a1949673857352739173607397539453637276328471827153414031327063b9b3878173637260727681547143717031 3 7 (58489717684910) box27919_13_gram98 box27919_13_gram99
private theorem box27919_13_gram97_checked : box27919_13_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram96_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram97_run box27919_13_gram97_left_eq box27919_13_gram97_right_eq box27919_13_gram98_checked box27919_13_gram99_checked

private def box27919_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram96_right.bind (run row27919Orientation.signs 32 0xa274a754a593a3524231a740a540213032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a1749253a7914271967060b9b475a194b084967352739173217350739753945363727632b78184715341504142314031327063b9b387b785b475b17590838573817380736372607276815471537143717031))).map Grid.toRows)
private def box27919_13_gram100_run0 : Option (Grid 12) := box27919_13_gram100_run0Rows.map Grid.ofRows
private theorem box27919_13_gram100_run0_eq : (box27919_13_gram96_right.bind (run row27919Orientation.signs 32 0xa274a754a593a3524231a740a540213032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a1749253a7914271967060b9b475a194b084967352739173217350739753945363727632b78184715341504142314031327063b9b387b785b475b17590838573817380736372607276815471537143717031)) = box27919_13_gram100_run0 := by decide +kernel

private def box27919_13_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram100_run0.bind (run row27919Orientation.signs 32 0xa274a754a593a3524231a740a540213032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a1749253a7914271967060b9b475a194b084))).map Grid.toRows)
private def box27919_13_gram100_run32 : Option (Grid 12) := box27919_13_gram100_run32Rows.map Grid.ofRows
private theorem box27919_13_gram100_run32_eq : (box27919_13_gram100_run0.bind (run row27919Orientation.signs 32 0xa274a754a593a3524231a740a540213032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a1749253a7914271967060b9b475a194b084)) = box27919_13_gram100_run32 := by decide +kernel

private theorem box27919_13_gram100_run : box27919_13_gram96_right.bind (run row27919Orientation.signs 64 0xa274a754a593a3524231a740a540213032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a1749253a7914271967060b9b475a194b084967352739173217350739753945363727632b78184715341504142314031327063b9b387b785b475b17590838573817380736372607276815471537143717031) = box27919_13_gram100_run32 :=
  run_from_eq row27919Orientation.signs 32 32 0xa274a754a593a3524231a740a540213032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a1749253a7914271967060b9b475a194b084967352739173217350739753945363727632b78184715341504142314031327063b9b387b785b475b17590838573817380736372607276815471537143717031 box27919_13_gram100_run0_eq (box27919_13_gram100_run32_eq)

def box27919_13_gram100 : Tree 12 := .close 64 0xa274a754a593a3524231a740a540213032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a1749253a7914271967060b9b475a194b084967352739173217350739753945363727632b78184715341504142314031327063b9b387b785b475b17590838573817380736372607276815471537143717031
private theorem box27919_13_gram100_checked : box27919_13_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram96_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram100_run (by decide +kernel)

def box27919_13_gram96 : Tree 12 := .split 13 0x9681b37561849873917321739853975384713270b78585738173 1 7 (-76916731102028) box27919_13_gram97 box27919_13_gram100
private theorem box27919_13_gram96_checked : box27919_13_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram92_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram96_run box27919_13_gram96_left_eq box27919_13_gram96_right_eq box27919_13_gram97_checked box27919_13_gram100_checked

def box27919_13_gram92 : Tree 12 := .split 7 0x9853615285738471534143717031 3 7 (55689042631948) box27919_13_gram93 box27919_13_gram96
private theorem box27919_13_gram92_checked : box27919_13_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram84_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram92_run box27919_13_gram92_left_eq box27919_13_gram92_right_eq box27919_13_gram93_checked box27919_13_gram96_checked

def box27919_13_gram84 : Tree 12 := .split 2 0x85418173 1 7 (-82387224324217) box27919_13_gram85 box27919_13_gram92
theorem box27919_13_gram84_checked : box27919_13_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram84_run box27919_13_gram84_left_eq box27919_13_gram84_right_eq box27919_13_gram85_checked box27919_13_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
