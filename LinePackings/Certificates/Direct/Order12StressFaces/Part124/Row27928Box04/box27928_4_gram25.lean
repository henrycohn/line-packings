module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box04.Bounds

/-! # Gram checks for row 27928 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165))).map Grid.toRows)
private def box27928_4_gram25_run0 : Option (Grid 12) := box27928_4_gram25_run0Rows.map Grid.ofRows
private theorem box27928_4_gram25_run0_eq : (box27928_4_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165)) = box27928_4_gram25_run0 := by decide +kernel

private theorem box27928_4_gram25_run : box27928_4_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165) = box27928_4_gram25_run0 :=
  box27928_4_gram25_run0_eq

private def box27928_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram25_run0 0 0 1 9 (60367850846480) false).map Grid.toRows)
private def box27928_4_gram25_left : Option (Grid 12) := box27928_4_gram25_leftRows.map Grid.ofRows
private theorem box27928_4_gram25_left_eq : splitChild? row27928Orientation.signs box27928_4_gram25_run0 0 0 1 9 (60367850846480) false = box27928_4_gram25_left := by decide +kernel

private def box27928_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram25_run0 0 0 1 9 (60367850846480) true).map Grid.toRows)
private def box27928_4_gram25_right : Option (Grid 12) := box27928_4_gram25_rightRows.map Grid.ofRows
private theorem box27928_4_gram25_right_eq : splitChild? row27928Orientation.signs box27928_4_gram25_run0 0 0 1 9 (60367850846480) true = box27928_4_gram25_right := by decide +kernel

private def box27928_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram25_left.bind (run row27928Orientation.signs 3 0x619282912190))).map Grid.toRows)
private def box27928_4_gram26_run0 : Option (Grid 12) := box27928_4_gram26_run0Rows.map Grid.ofRows
private theorem box27928_4_gram26_run0_eq : (box27928_4_gram25_left.bind (run row27928Orientation.signs 3 0x619282912190)) = box27928_4_gram26_run0 := by decide +kernel

private theorem box27928_4_gram26_run : box27928_4_gram25_left.bind (run row27928Orientation.signs 3 0x619282912190) = box27928_4_gram26_run0 :=
  box27928_4_gram26_run0_eq

private def box27928_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram26_run0 0 0 1 6 (118940680663391) false).map Grid.toRows)
private def box27928_4_gram26_left : Option (Grid 12) := box27928_4_gram26_leftRows.map Grid.ofRows
private theorem box27928_4_gram26_left_eq : splitChild? row27928Orientation.signs box27928_4_gram26_run0 0 0 1 6 (118940680663391) false = box27928_4_gram26_left := by decide +kernel

private def box27928_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram26_run0 0 0 1 6 (118940680663391) true).map Grid.toRows)
private def box27928_4_gram26_right : Option (Grid 12) := box27928_4_gram26_rightRows.map Grid.ofRows
private theorem box27928_4_gram26_right_eq : splitChild? row27928Orientation.signs box27928_4_gram26_run0 0 0 1 6 (118940680663391) true = box27928_4_gram26_right := by decide +kernel

private def box27928_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram26_left.bind (run row27928Orientation.signs 2 0xa1968621))).map Grid.toRows)
private def box27928_4_gram27_run0 : Option (Grid 12) := box27928_4_gram27_run0Rows.map Grid.ofRows
private theorem box27928_4_gram27_run0_eq : (box27928_4_gram26_left.bind (run row27928Orientation.signs 2 0xa1968621)) = box27928_4_gram27_run0 := by decide +kernel

private theorem box27928_4_gram27_run : box27928_4_gram26_left.bind (run row27928Orientation.signs 2 0xa1968621) = box27928_4_gram27_run0 :=
  box27928_4_gram27_run0_eq

private def box27928_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram27_run0 0 0 1 9 (41432913293477) false).map Grid.toRows)
private def box27928_4_gram27_left : Option (Grid 12) := box27928_4_gram27_leftRows.map Grid.ofRows
private theorem box27928_4_gram27_left_eq : splitChild? row27928Orientation.signs box27928_4_gram27_run0 0 0 1 9 (41432913293477) false = box27928_4_gram27_left := by decide +kernel

private def box27928_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram27_run0 0 0 1 9 (41432913293477) true).map Grid.toRows)
private def box27928_4_gram27_right : Option (Grid 12) := box27928_4_gram27_rightRows.map Grid.ofRows
private theorem box27928_4_gram27_right_eq : splitChild? row27928Orientation.signs box27928_4_gram27_run0 0 0 1 9 (41432913293477) true = box27928_4_gram27_right := by decide +kernel

private def box27928_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram27_left.bind (run row27928Orientation.signs 21 0x8463649184a9952194a0a06294a12190a296a1968193608386914391a291809160919261526190312190))).map Grid.toRows)
private def box27928_4_gram28_run0 : Option (Grid 12) := box27928_4_gram28_run0Rows.map Grid.ofRows
private theorem box27928_4_gram28_run0_eq : (box27928_4_gram27_left.bind (run row27928Orientation.signs 21 0x8463649184a9952194a0a06294a12190a296a1968193608386914391a291809160919261526190312190)) = box27928_4_gram28_run0 := by decide +kernel

private theorem box27928_4_gram28_run : box27928_4_gram27_left.bind (run row27928Orientation.signs 21 0x8463649184a9952194a0a06294a12190a296a1968193608386914391a291809160919261526190312190) = box27928_4_gram28_run0 :=
  box27928_4_gram28_run0_eq

private def box27928_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram28_run0 0 0 1 6 (103618388091144) false).map Grid.toRows)
private def box27928_4_gram28_left : Option (Grid 12) := box27928_4_gram28_leftRows.map Grid.ofRows
private theorem box27928_4_gram28_left_eq : splitChild? row27928Orientation.signs box27928_4_gram28_run0 0 0 1 6 (103618388091144) false = box27928_4_gram28_left := by decide +kernel

private def box27928_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram28_run0 0 0 1 6 (103618388091144) true).map Grid.toRows)
private def box27928_4_gram28_right : Option (Grid 12) := box27928_4_gram28_rightRows.map Grid.ofRows
private theorem box27928_4_gram28_right_eq : splitChild? row27928Orientation.signs box27928_4_gram28_run0 0 0 1 6 (103618388091144) true = box27928_4_gram28_right := by decide +kernel

private def box27928_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram28_left.bind (run row27928Orientation.signs 32 0x9042429140919421942042b7b253b491b490b398b986b186b983b6534291409153613261b0616031b398b186b695b98394a1b398a196b083b953869195615261))).map Grid.toRows)
private def box27928_4_gram29_run0 : Option (Grid 12) := box27928_4_gram29_run0Rows.map Grid.ofRows
private theorem box27928_4_gram29_run0_eq : (box27928_4_gram28_left.bind (run row27928Orientation.signs 32 0x9042429140919421942042b7b253b491b490b398b986b186b983b6534291409153613261b0616031b398b186b695b98394a1b398a196b083b953869195615261)) = box27928_4_gram29_run0 := by decide +kernel

private theorem box27928_4_gram29_run : box27928_4_gram28_left.bind (run row27928Orientation.signs 32 0x9042429140919421942042b7b253b491b490b398b986b186b983b6534291409153613261b0616031b398b186b695b98394a1b398a196b083b953869195615261) = box27928_4_gram29_run0 :=
  box27928_4_gram29_run0_eq

def box27928_4_gram29 : Tree 12 := .close 32 0x9042429140919421942042b7b253b491b490b398b986b186b983b6534291409153613261b0616031b398b186b695b98394a1b398a196b083b953869195615261
private theorem box27928_4_gram29_checked : box27928_4_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box27928_4_gram29_run (by decide +kernel)

private def box27928_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram28_right.bind (run row27928Orientation.signs 32 0x9421942042b7b253b49194a0b486b386b186b983b65384916491409194a0b386b6534091532194a0b398b983a062526121903210b398a2962196b1659083b953869180916091956192616031))).map Grid.toRows)
private def box27928_4_gram30_run0 : Option (Grid 12) := box27928_4_gram30_run0Rows.map Grid.ofRows
private theorem box27928_4_gram30_run0_eq : (box27928_4_gram28_right.bind (run row27928Orientation.signs 32 0x9421942042b7b253b49194a0b486b386b186b983b65384916491409194a0b386b6534091532194a0b398b983a062526121903210b398a2962196b1659083b953869180916091956192616031)) = box27928_4_gram30_run0 := by decide +kernel

private def box27928_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram30_run0.bind (run row27928Orientation.signs 6 0x9421942042b7b253b49194a0))).map Grid.toRows)
private def box27928_4_gram30_run32 : Option (Grid 12) := box27928_4_gram30_run32Rows.map Grid.ofRows
private theorem box27928_4_gram30_run32_eq : (box27928_4_gram30_run0.bind (run row27928Orientation.signs 6 0x9421942042b7b253b49194a0)) = box27928_4_gram30_run32 := by decide +kernel

private theorem box27928_4_gram30_run : box27928_4_gram28_right.bind (run row27928Orientation.signs 38 0x9421942042b7b253b49194a0b486b386b186b983b65384916491409194a0b386b6534091532194a0b398b983a062526121903210b398a2962196b1659083b953869180916091956192616031) = box27928_4_gram30_run32 :=
  run_from_eq row27928Orientation.signs 32 6 0x9421942042b7b253b49194a0b486b386b186b983b65384916491409194a0b386b6534091532194a0b398b983a062526121903210b398a2962196b1659083b953869180916091956192616031 box27928_4_gram30_run0_eq (box27928_4_gram30_run32_eq)

def box27928_4_gram30 : Tree 12 := .close 38 0x9421942042b7b253b49194a0b486b386b186b983b65384916491409194a0b386b6534091532194a0b398b983a062526121903210b398a2962196b1659083b953869180916091956192616031
private theorem box27928_4_gram30_checked : box27928_4_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box27928_4_gram30_run (by decide +kernel)

def box27928_4_gram28 : Tree 12 := .split 21 0x8463649184a9952194a0a06294a12190a296a1968193608386914391a291809160919261526190312190 1 6 (103618388091144) box27928_4_gram29 box27928_4_gram30
private theorem box27928_4_gram28_checked : box27928_4_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box27928_4_gram28_run box27928_4_gram28_left_eq box27928_4_gram28_right_eq box27928_4_gram29_checked box27928_4_gram30_checked

private def box27928_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram27_right.bind (run row27928Orientation.signs 32 0x42b74287b48687648472764284916491429194a042b7b486b685b2839083b463847284916491439182914291809140918621852194a0219063a9b386a386b685908384635263a062649140918561436192618621852194a021908410a29661926092a0628691a391829132918091926132612190a296a196819352636092a29132919261903160212190))).map Grid.toRows)
private def box27928_4_gram31_run0 : Option (Grid 12) := box27928_4_gram31_run0Rows.map Grid.ofRows
private theorem box27928_4_gram31_run0_eq : (box27928_4_gram27_right.bind (run row27928Orientation.signs 32 0x42b74287b48687648472764284916491429194a042b7b486b685b2839083b463847284916491439182914291809140918621852194a0219063a9b386a386b685908384635263a062649140918561436192618621852194a021908410a29661926092a0628691a391829132918091926132612190a296a196819352636092a29132919261903160212190)) = box27928_4_gram31_run0 := by decide +kernel

private def box27928_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram31_run0.bind (run row27928Orientation.signs 32 0x42b74287b48687648472764284916491429194a042b7b486b685b2839083b463847284916491439182914291809140918621852194a0219063a9b386a386b685908384635263a0626491))).map Grid.toRows)
private def box27928_4_gram31_run32 : Option (Grid 12) := box27928_4_gram31_run32Rows.map Grid.ofRows
private theorem box27928_4_gram31_run32_eq : (box27928_4_gram31_run0.bind (run row27928Orientation.signs 32 0x42b74287b48687648472764284916491429194a042b7b486b685b2839083b463847284916491439182914291809140918621852194a0219063a9b386a386b685908384635263a0626491)) = box27928_4_gram31_run32 := by decide +kernel

private def box27928_4_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram31_run32.bind (run row27928Orientation.signs 5 0x42b74287b48687648472))).map Grid.toRows)
private def box27928_4_gram31_run64 : Option (Grid 12) := box27928_4_gram31_run64Rows.map Grid.ofRows
private theorem box27928_4_gram31_run64_eq : (box27928_4_gram31_run32.bind (run row27928Orientation.signs 5 0x42b74287b48687648472)) = box27928_4_gram31_run64 := by decide +kernel

private theorem box27928_4_gram31_run : box27928_4_gram27_right.bind (run row27928Orientation.signs 69 0x42b74287b48687648472764284916491429194a042b7b486b685b2839083b463847284916491439182914291809140918621852194a0219063a9b386a386b685908384635263a062649140918561436192618621852194a021908410a29661926092a0628691a391829132918091926132612190a296a196819352636092a29132919261903160212190) = box27928_4_gram31_run64 :=
  run_from_eq row27928Orientation.signs 32 37 0x42b74287b48687648472764284916491429194a042b7b486b685b2839083b463847284916491439182914291809140918621852194a0219063a9b386a386b685908384635263a062649140918561436192618621852194a021908410a29661926092a0628691a391829132918091926132612190a296a196819352636092a29132919261903160212190 box27928_4_gram31_run0_eq (run_from_eq row27928Orientation.signs 32 5 0x42b74287b48687648472764284916491429194a042b7b486b685b2839083b463847284916491439182914291809140918621852194a0219063a9b386a386b685908384635263a0626491 box27928_4_gram31_run32_eq (box27928_4_gram31_run64_eq))

def box27928_4_gram31 : Tree 12 := .close 69 0x42b74287b48687648472764284916491429194a042b7b486b685b2839083b463847284916491439182914291809140918621852194a0219063a9b386a386b685908384635263a062649140918561436192618621852194a021908410a29661926092a0628691a391829132918091926132612190a296a196819352636092a29132919261903160212190
private theorem box27928_4_gram31_checked : box27928_4_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box27928_4_gram31_run (by decide +kernel)

def box27928_4_gram27 : Tree 12 := .split 2 0xa1968621 1 9 (41432913293477) box27928_4_gram28 box27928_4_gram31
private theorem box27928_4_gram27_checked : box27928_4_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box27928_4_gram27_run box27928_4_gram27_left_eq box27928_4_gram27_right_eq box27928_4_gram28_checked box27928_4_gram31_checked

private def box27928_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram26_right.bind (run row27928Orientation.signs 32 0xb274b463b653b253b472649143914291526142316321532194a02190b386b685b28385635263b653b25363926192b3829162a062863285328691a291829163215321902160212190912092103210a19621968193b28361929162926152613261))).map Grid.toRows)
private def box27928_4_gram32_run0 : Option (Grid 12) := box27928_4_gram32_run0Rows.map Grid.ofRows
private theorem box27928_4_gram32_run0_eq : (box27928_4_gram26_right.bind (run row27928Orientation.signs 32 0xb274b463b653b253b472649143914291526142316321532194a02190b386b685b28385635263b653b25363926192b3829162a062863285328691a291829163215321902160212190912092103210a19621968193b28361929162926152613261)) = box27928_4_gram32_run0 := by decide +kernel

private def box27928_4_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram32_run0.bind (run row27928Orientation.signs 16 0xb274b463b653b253b472649143914291526142316321532194a02190b386b685))).map Grid.toRows)
private def box27928_4_gram32_run32 : Option (Grid 12) := box27928_4_gram32_run32Rows.map Grid.ofRows
private theorem box27928_4_gram32_run32_eq : (box27928_4_gram32_run0.bind (run row27928Orientation.signs 16 0xb274b463b653b253b472649143914291526142316321532194a02190b386b685)) = box27928_4_gram32_run32 := by decide +kernel

private theorem box27928_4_gram32_run : box27928_4_gram26_right.bind (run row27928Orientation.signs 48 0xb274b463b653b253b472649143914291526142316321532194a02190b386b685b28385635263b653b25363926192b3829162a062863285328691a291829163215321902160212190912092103210a19621968193b28361929162926152613261) = box27928_4_gram32_run32 :=
  run_from_eq row27928Orientation.signs 32 16 0xb274b463b653b253b472649143914291526142316321532194a02190b386b685b28385635263b653b25363926192b3829162a062863285328691a291829163215321902160212190912092103210a19621968193b28361929162926152613261 box27928_4_gram32_run0_eq (box27928_4_gram32_run32_eq)

def box27928_4_gram32 : Tree 12 := .close 48 0xb274b463b653b253b472649143914291526142316321532194a02190b386b685b28385635263b653b25363926192b3829162a062863285328691a291829163215321902160212190912092103210a19621968193b28361929162926152613261
private theorem box27928_4_gram32_checked : box27928_4_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box27928_4_gram32_run (by decide +kernel)

def box27928_4_gram26 : Tree 12 := .split 3 0x619282912190 1 6 (118940680663391) box27928_4_gram27 box27928_4_gram32
private theorem box27928_4_gram26_checked : box27928_4_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box27928_4_gram26_run box27928_4_gram26_left_eq box27928_4_gram26_right_eq box27928_4_gram27_checked box27928_4_gram32_checked

private def box27928_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram25_right.bind (run row27928Orientation.signs 5 0x92102196916290312190))).map Grid.toRows)
private def box27928_4_gram33_run0 : Option (Grid 12) := box27928_4_gram33_run0Rows.map Grid.ofRows
private theorem box27928_4_gram33_run0_eq : (box27928_4_gram25_right.bind (run row27928Orientation.signs 5 0x92102196916290312190)) = box27928_4_gram33_run0 := by decide +kernel

private theorem box27928_4_gram33_run : box27928_4_gram25_right.bind (run row27928Orientation.signs 5 0x92102196916290312190) = box27928_4_gram33_run0 :=
  box27928_4_gram33_run0_eq

def box27928_4_gram33 : Tree 12 := .close 5 0x92102196916290312190
private theorem box27928_4_gram33_checked : box27928_4_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box27928_4_gram33_run (by decide +kernel)

def box27928_4_gram25 : Tree 12 := .split 3 0x91622190b165 1 9 (60367850846480) box27928_4_gram26 box27928_4_gram33
theorem box27928_4_gram25_checked : box27928_4_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_4_gram25_run box27928_4_gram25_left_eq box27928_4_gram25_right_eq box27928_4_gram26_checked box27928_4_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
