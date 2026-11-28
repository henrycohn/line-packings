module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_5_gram185_run : box18909_5_gram165_right.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram165_right :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram165_right

private def box18909_5_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram165_right 0 0 5 9 (92181634401681) false).map Grid.toRows)
private def box18909_5_gram185_left : Option (Grid 12) := box18909_5_gram185_leftRows.map Grid.ofRows
private theorem box18909_5_gram185_left_eq : splitChild? row18909Orientation.signs box18909_5_gram165_right 0 0 5 9 (92181634401681) false = box18909_5_gram185_left := by decide +kernel

private def box18909_5_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram165_right 0 0 5 9 (92181634401681) true).map Grid.toRows)
private def box18909_5_gram185_right : Option (Grid 12) := box18909_5_gram185_rightRows.map Grid.ofRows
private theorem box18909_5_gram185_right_eq : splitChild? row18909Orientation.signs box18909_5_gram165_right 0 0 5 9 (92181634401681) true = box18909_5_gram185_right := by decide +kernel

private def box18909_5_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram185_left.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_5_gram186_run0 : Option (Grid 12) := box18909_5_gram186_run0Rows.map Grid.ofRows
private theorem box18909_5_gram186_run0_eq : (box18909_5_gram185_left.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_5_gram186_run0 := by decide +kernel

private theorem box18909_5_gram186_run : box18909_5_gram185_left.bind (run row18909Orientation.signs 2 0x43955491) = box18909_5_gram186_run0 :=
  box18909_5_gram186_run0_eq

private def box18909_5_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram186_run0 0 0 1 9 (110169213205850) false).map Grid.toRows)
private def box18909_5_gram186_left : Option (Grid 12) := box18909_5_gram186_leftRows.map Grid.ofRows
private theorem box18909_5_gram186_left_eq : splitChild? row18909Orientation.signs box18909_5_gram186_run0 0 0 1 9 (110169213205850) false = box18909_5_gram186_left := by decide +kernel

private def box18909_5_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram186_run0 0 0 1 9 (110169213205850) true).map Grid.toRows)
private def box18909_5_gram186_right : Option (Grid 12) := box18909_5_gram186_rightRows.map Grid.ofRows
private theorem box18909_5_gram186_right_eq : splitChild? row18909Orientation.signs box18909_5_gram186_run0 0 0 1 9 (110169213205850) true = box18909_5_gram186_right := by decide +kernel

private theorem box18909_5_gram187_run : box18909_5_gram186_left.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram186_left :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram186_left

private def box18909_5_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram186_left 0 0 3 9 (-42361172280489) false).map Grid.toRows)
private def box18909_5_gram187_left : Option (Grid 12) := box18909_5_gram187_leftRows.map Grid.ofRows
private theorem box18909_5_gram187_left_eq : splitChild? row18909Orientation.signs box18909_5_gram186_left 0 0 3 9 (-42361172280489) false = box18909_5_gram187_left := by decide +kernel

private def box18909_5_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram186_left 0 0 3 9 (-42361172280489) true).map Grid.toRows)
private def box18909_5_gram187_right : Option (Grid 12) := box18909_5_gram187_rightRows.map Grid.ofRows
private theorem box18909_5_gram187_right_eq : splitChild? row18909Orientation.signs box18909_5_gram186_left 0 0 3 9 (-42361172280489) true = box18909_5_gram187_right := by decide +kernel

private def box18909_5_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram187_left.bind (run row18909Orientation.signs 3 0x423140314391))).map Grid.toRows)
private def box18909_5_gram188_run0 : Option (Grid 12) := box18909_5_gram188_run0Rows.map Grid.ofRows
private theorem box18909_5_gram188_run0_eq : (box18909_5_gram187_left.bind (run row18909Orientation.signs 3 0x423140314391)) = box18909_5_gram188_run0 := by decide +kernel

private theorem box18909_5_gram188_run : box18909_5_gram187_left.bind (run row18909Orientation.signs 3 0x423140314391) = box18909_5_gram188_run0 :=
  box18909_5_gram188_run0_eq

private def box18909_5_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram188_run0 0 0 5 9 (73863735497860) false).map Grid.toRows)
private def box18909_5_gram188_left : Option (Grid 12) := box18909_5_gram188_leftRows.map Grid.ofRows
private theorem box18909_5_gram188_left_eq : splitChild? row18909Orientation.signs box18909_5_gram188_run0 0 0 5 9 (73863735497860) false = box18909_5_gram188_left := by decide +kernel

private def box18909_5_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram188_run0 0 0 5 9 (73863735497860) true).map Grid.toRows)
private def box18909_5_gram188_right : Option (Grid 12) := box18909_5_gram188_rightRows.map Grid.ofRows
private theorem box18909_5_gram188_right_eq : splitChild? row18909Orientation.signs box18909_5_gram188_run0 0 0 5 9 (73863735497860) true = box18909_5_gram188_right := by decide +kernel

private def box18909_5_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram188_left.bind (run row18909Orientation.signs 20 0x61946453615265326591639121303210219661946493619363926390609243959253549153919051))).map Grid.toRows)
private def box18909_5_gram189_run0 : Option (Grid 12) := box18909_5_gram189_run0Rows.map Grid.ofRows
private theorem box18909_5_gram189_run0_eq : (box18909_5_gram188_left.bind (run row18909Orientation.signs 20 0x61946453615265326591639121303210219661946493619363926390609243959253549153919051)) = box18909_5_gram189_run0 := by decide +kernel

private theorem box18909_5_gram189_run : box18909_5_gram188_left.bind (run row18909Orientation.signs 20 0x61946453615265326591639121303210219661946493619363926390609243959253549153919051) = box18909_5_gram189_run0 :=
  box18909_5_gram189_run0_eq

def box18909_5_gram189 : Tree 12 := .close 20 0x61946453615265326591639121303210219661946493619363926390609243959253549153919051
private theorem box18909_5_gram189_checked : box18909_5_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram188_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram189_run (by decide +kernel)

private def box18909_5_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram188_right.bind (run row18909Orientation.signs 20 0x54212130542032104296219661946453615265326391619465936493639263906092925354919051))).map Grid.toRows)
private def box18909_5_gram190_run0 : Option (Grid 12) := box18909_5_gram190_run0Rows.map Grid.ofRows
private theorem box18909_5_gram190_run0_eq : (box18909_5_gram188_right.bind (run row18909Orientation.signs 20 0x54212130542032104296219661946453615265326391619465936493639263906092925354919051)) = box18909_5_gram190_run0 := by decide +kernel

private theorem box18909_5_gram190_run : box18909_5_gram188_right.bind (run row18909Orientation.signs 20 0x54212130542032104296219661946453615265326391619465936493639263906092925354919051) = box18909_5_gram190_run0 :=
  box18909_5_gram190_run0_eq

def box18909_5_gram190 : Tree 12 := .close 20 0x54212130542032104296219661946453615265326391619465936493639263906092925354919051
private theorem box18909_5_gram190_checked : box18909_5_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram188_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram190_run (by decide +kernel)

def box18909_5_gram188 : Tree 12 := .split 3 0x423140314391 5 9 (73863735497860) box18909_5_gram189 box18909_5_gram190
private theorem box18909_5_gram188_checked : box18909_5_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram187_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram188_run box18909_5_gram188_left_eq box18909_5_gram188_right_eq box18909_5_gram189_checked box18909_5_gram190_checked

private def box18909_5_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram187_right.bind (run row18909Orientation.signs 3 0x423192534391))).map Grid.toRows)
private def box18909_5_gram191_run0 : Option (Grid 12) := box18909_5_gram191_run0Rows.map Grid.ofRows
private theorem box18909_5_gram191_run0_eq : (box18909_5_gram187_right.bind (run row18909Orientation.signs 3 0x423192534391)) = box18909_5_gram191_run0 := by decide +kernel

private theorem box18909_5_gram191_run : box18909_5_gram187_right.bind (run row18909Orientation.signs 3 0x423192534391) = box18909_5_gram191_run0 :=
  box18909_5_gram191_run0_eq

private def box18909_5_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram191_run0 0 0 5 9 (73863735497860) false).map Grid.toRows)
private def box18909_5_gram191_left : Option (Grid 12) := box18909_5_gram191_leftRows.map Grid.ofRows
private theorem box18909_5_gram191_left_eq : splitChild? row18909Orientation.signs box18909_5_gram191_run0 0 0 5 9 (73863735497860) false = box18909_5_gram191_left := by decide +kernel

private def box18909_5_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram191_run0 0 0 5 9 (73863735497860) true).map Grid.toRows)
private def box18909_5_gram191_right : Option (Grid 12) := box18909_5_gram191_rightRows.map Grid.ofRows
private theorem box18909_5_gram191_right_eq : splitChild? row18909Orientation.signs box18909_5_gram191_run0 0 0 5 9 (73863735497860) true = box18909_5_gram191_right := by decide +kernel

private def box18909_5_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram191_left.bind (run row18909Orientation.signs 16 0x6152653265916391324121303210429621966194649361936392639092539051))).map Grid.toRows)
private def box18909_5_gram192_run0 : Option (Grid 12) := box18909_5_gram192_run0Rows.map Grid.ofRows
private theorem box18909_5_gram192_run0_eq : (box18909_5_gram191_left.bind (run row18909Orientation.signs 16 0x6152653265916391324121303210429621966194649361936392639092539051)) = box18909_5_gram192_run0 := by decide +kernel

private theorem box18909_5_gram192_run : box18909_5_gram191_left.bind (run row18909Orientation.signs 16 0x6152653265916391324121303210429621966194649361936392639092539051) = box18909_5_gram192_run0 :=
  box18909_5_gram192_run0_eq

def box18909_5_gram192 : Tree 12 := .close 16 0x6152653265916391324121303210429621966194649361936392639092539051
private theorem box18909_5_gram192_checked : box18909_5_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram191_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram192_run (by decide +kernel)

private def box18909_5_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram191_right.bind (run row18909Orientation.signs 13 0x4321213032104296219661946493619363926390925360929051))).map Grid.toRows)
private def box18909_5_gram193_run0 : Option (Grid 12) := box18909_5_gram193_run0Rows.map Grid.ofRows
private theorem box18909_5_gram193_run0_eq : (box18909_5_gram191_right.bind (run row18909Orientation.signs 13 0x4321213032104296219661946493619363926390925360929051)) = box18909_5_gram193_run0 := by decide +kernel

private theorem box18909_5_gram193_run : box18909_5_gram191_right.bind (run row18909Orientation.signs 13 0x4321213032104296219661946493619363926390925360929051) = box18909_5_gram193_run0 :=
  box18909_5_gram193_run0_eq

def box18909_5_gram193 : Tree 12 := .close 13 0x4321213032104296219661946493619363926390925360929051
private theorem box18909_5_gram193_checked : box18909_5_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram191_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram193_run (by decide +kernel)

def box18909_5_gram191 : Tree 12 := .split 3 0x423192534391 5 9 (73863735497860) box18909_5_gram192 box18909_5_gram193
private theorem box18909_5_gram191_checked : box18909_5_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram187_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram191_run box18909_5_gram191_left_eq box18909_5_gram191_right_eq box18909_5_gram192_checked box18909_5_gram193_checked

def box18909_5_gram187 : Tree 12 := .split 0 0x0 3 9 (-42361172280489) box18909_5_gram188 box18909_5_gram191
private theorem box18909_5_gram187_checked : box18909_5_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram186_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram187_run box18909_5_gram187_left_eq box18909_5_gram187_right_eq box18909_5_gram188_checked box18909_5_gram191_checked

private def box18909_5_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram186_right.bind (run row18909Orientation.signs 9 0x917421537491539191747495719475915491))).map Grid.toRows)
private def box18909_5_gram194_run0 : Option (Grid 12) := box18909_5_gram194_run0Rows.map Grid.ofRows
private theorem box18909_5_gram194_run0_eq : (box18909_5_gram186_right.bind (run row18909Orientation.signs 9 0x917421537491539191747495719475915491)) = box18909_5_gram194_run0 := by decide +kernel

private theorem box18909_5_gram194_run : box18909_5_gram186_right.bind (run row18909Orientation.signs 9 0x917421537491539191747495719475915491) = box18909_5_gram194_run0 :=
  box18909_5_gram194_run0_eq

private def box18909_5_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram194_run0 0 0 3 9 (-42361172280489) false).map Grid.toRows)
private def box18909_5_gram194_left : Option (Grid 12) := box18909_5_gram194_leftRows.map Grid.ofRows
private theorem box18909_5_gram194_left_eq : splitChild? row18909Orientation.signs box18909_5_gram194_run0 0 0 3 9 (-42361172280489) false = box18909_5_gram194_left := by decide +kernel

private def box18909_5_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram194_run0 0 0 3 9 (-42361172280489) true).map Grid.toRows)
private def box18909_5_gram194_right : Option (Grid 12) := box18909_5_gram194_rightRows.map Grid.ofRows
private theorem box18909_5_gram194_right_eq : splitChild? row18909Orientation.signs box18909_5_gram194_run0 0 0 3 9 (-42361172280489) true = box18909_5_gram194_right := by decide +kernel

private def box18909_5_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram194_left.bind (run row18909Orientation.signs 22 0x9541542042966493639240316390321092532153609243519051423150313210925321535491539143919531))).map Grid.toRows)
private def box18909_5_gram195_run0 : Option (Grid 12) := box18909_5_gram195_run0Rows.map Grid.ofRows
private theorem box18909_5_gram195_run0_eq : (box18909_5_gram194_left.bind (run row18909Orientation.signs 22 0x9541542042966493639240316390321092532153609243519051423150313210925321535491539143919531)) = box18909_5_gram195_run0 := by decide +kernel

private theorem box18909_5_gram195_run : box18909_5_gram194_left.bind (run row18909Orientation.signs 22 0x9541542042966493639240316390321092532153609243519051423150313210925321535491539143919531) = box18909_5_gram195_run0 :=
  box18909_5_gram195_run0_eq

def box18909_5_gram195 : Tree 12 := .close 22 0x9541542042966493639240316390321092532153609243519051423150313210925321535491539143919531
private theorem box18909_5_gram195_checked : box18909_5_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram194_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram195_run (by decide +kernel)

private def box18909_5_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram194_right.bind (run row18909Orientation.signs 30 0x219661956194659392636453615265326391321061946593649321536392639021303210925321536092905121303210925321535391439121303210))).map Grid.toRows)
private def box18909_5_gram196_run0 : Option (Grid 12) := box18909_5_gram196_run0Rows.map Grid.ofRows
private theorem box18909_5_gram196_run0_eq : (box18909_5_gram194_right.bind (run row18909Orientation.signs 30 0x219661956194659392636453615265326391321061946593649321536392639021303210925321536092905121303210925321535391439121303210)) = box18909_5_gram196_run0 := by decide +kernel

private theorem box18909_5_gram196_run : box18909_5_gram194_right.bind (run row18909Orientation.signs 30 0x219661956194659392636453615265326391321061946593649321536392639021303210925321536092905121303210925321535391439121303210) = box18909_5_gram196_run0 :=
  box18909_5_gram196_run0_eq

def box18909_5_gram196 : Tree 12 := .close 30 0x219661956194659392636453615265326391321061946593649321536392639021303210925321536092905121303210925321535391439121303210
private theorem box18909_5_gram196_checked : box18909_5_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram194_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram196_run (by decide +kernel)

def box18909_5_gram194 : Tree 12 := .split 9 0x917421537491539191747495719475915491 3 9 (-42361172280489) box18909_5_gram195 box18909_5_gram196
private theorem box18909_5_gram194_checked : box18909_5_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram186_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram194_run box18909_5_gram194_left_eq box18909_5_gram194_right_eq box18909_5_gram195_checked box18909_5_gram196_checked

def box18909_5_gram186 : Tree 12 := .split 2 0x43955491 1 9 (110169213205850) box18909_5_gram187 box18909_5_gram194
private theorem box18909_5_gram186_checked : box18909_5_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram185_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram186_run box18909_5_gram186_left_eq box18909_5_gram186_right_eq box18909_5_gram187_checked box18909_5_gram194_checked

private def box18909_5_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram185_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_5_gram197_run0 : Option (Grid 12) := box18909_5_gram197_run0Rows.map Grid.ofRows
private theorem box18909_5_gram197_run0_eq : (box18909_5_gram185_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_5_gram197_run0 := by decide +kernel

private theorem box18909_5_gram197_run : box18909_5_gram185_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_5_gram197_run0 :=
  box18909_5_gram197_run0_eq

private def box18909_5_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram197_run0 0 0 1 9 (110426758263171) false).map Grid.toRows)
private def box18909_5_gram197_left : Option (Grid 12) := box18909_5_gram197_leftRows.map Grid.ofRows
private theorem box18909_5_gram197_left_eq : splitChild? row18909Orientation.signs box18909_5_gram197_run0 0 0 1 9 (110426758263171) false = box18909_5_gram197_left := by decide +kernel

private def box18909_5_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram197_run0 0 0 1 9 (110426758263171) true).map Grid.toRows)
private def box18909_5_gram197_right : Option (Grid 12) := box18909_5_gram197_rightRows.map Grid.ofRows
private theorem box18909_5_gram197_right_eq : splitChild? row18909Orientation.signs box18909_5_gram197_run0 0 0 1 9 (110426758263171) true = box18909_5_gram197_right := by decide +kernel

private def box18909_5_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram197_left.bind (run row18909Orientation.signs 3 0x439561945491))).map Grid.toRows)
private def box18909_5_gram198_run0 : Option (Grid 12) := box18909_5_gram198_run0Rows.map Grid.ofRows
private theorem box18909_5_gram198_run0_eq : (box18909_5_gram197_left.bind (run row18909Orientation.signs 3 0x439561945491)) = box18909_5_gram198_run0 := by decide +kernel

private theorem box18909_5_gram198_run : box18909_5_gram197_left.bind (run row18909Orientation.signs 3 0x439561945491) = box18909_5_gram198_run0 :=
  box18909_5_gram198_run0_eq

private def box18909_5_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram198_run0 0 0 3 9 (-42361172280489) false).map Grid.toRows)
private def box18909_5_gram198_left : Option (Grid 12) := box18909_5_gram198_leftRows.map Grid.ofRows
private theorem box18909_5_gram198_left_eq : splitChild? row18909Orientation.signs box18909_5_gram198_run0 0 0 3 9 (-42361172280489) false = box18909_5_gram198_left := by decide +kernel

private def box18909_5_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram198_run0 0 0 3 9 (-42361172280489) true).map Grid.toRows)
private def box18909_5_gram198_right : Option (Grid 12) := box18909_5_gram198_rightRows.map Grid.ofRows
private theorem box18909_5_gram198_right_eq : splitChild? row18909Orientation.signs box18909_5_gram198_run0 0 0 3 9 (-42361172280489) true = box18909_5_gram198_right := by decide +kernel

private def box18909_5_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram198_left.bind (run row18909Orientation.signs 2 0x72939031))).map Grid.toRows)
private def box18909_5_gram199_run0 : Option (Grid 12) := box18909_5_gram199_run0Rows.map Grid.ofRows
private theorem box18909_5_gram199_run0_eq : (box18909_5_gram198_left.bind (run row18909Orientation.signs 2 0x72939031)) = box18909_5_gram199_run0 := by decide +kernel

private theorem box18909_5_gram199_run : box18909_5_gram198_left.bind (run row18909Orientation.signs 2 0x72939031) = box18909_5_gram199_run0 :=
  box18909_5_gram199_run0_eq

private def box18909_5_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram199_run0 0 0 5 9 (110499533305501) false).map Grid.toRows)
private def box18909_5_gram199_left : Option (Grid 12) := box18909_5_gram199_leftRows.map Grid.ofRows
private theorem box18909_5_gram199_left_eq : splitChild? row18909Orientation.signs box18909_5_gram199_run0 0 0 5 9 (110499533305501) false = box18909_5_gram199_left := by decide +kernel

private def box18909_5_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram199_run0 0 0 5 9 (110499533305501) true).map Grid.toRows)
private def box18909_5_gram199_right : Option (Grid 12) := box18909_5_gram199_rightRows.map Grid.ofRows
private theorem box18909_5_gram199_right_eq : splitChild? row18909Orientation.signs box18909_5_gram199_run0 0 0 5 9 (110499533305501) true = box18909_5_gram199_right := by decide +kernel

private def box18909_5_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram199_left.bind (run row18909Orientation.signs 1 0x6593))).map Grid.toRows)
private def box18909_5_gram200_run0 : Option (Grid 12) := box18909_5_gram200_run0Rows.map Grid.ofRows
private theorem box18909_5_gram200_run0_eq : (box18909_5_gram199_left.bind (run row18909Orientation.signs 1 0x6593)) = box18909_5_gram200_run0 := by decide +kernel

private theorem box18909_5_gram200_run : box18909_5_gram199_left.bind (run row18909Orientation.signs 1 0x6593) = box18909_5_gram200_run0 :=
  box18909_5_gram200_run0_eq

private def box18909_5_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram200_run0 0 0 1 9 (95813112385910) false).map Grid.toRows)
private def box18909_5_gram200_left : Option (Grid 12) := box18909_5_gram200_leftRows.map Grid.ofRows
private theorem box18909_5_gram200_left_eq : splitChild? row18909Orientation.signs box18909_5_gram200_run0 0 0 1 9 (95813112385910) false = box18909_5_gram200_left := by decide +kernel

private def box18909_5_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram200_run0 0 0 1 9 (95813112385910) true).map Grid.toRows)
private def box18909_5_gram200_right : Option (Grid 12) := box18909_5_gram200_rightRows.map Grid.ofRows
private theorem box18909_5_gram200_right_eq : splitChild? row18909Orientation.signs box18909_5_gram200_run0 0 0 1 9 (95813112385910) true = box18909_5_gram200_right := by decide +kernel

private def box18909_5_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram200_left.bind (run row18909Orientation.signs 20 0x42966453639265326391423163906194649392536052502163902130321021535491539143919031))).map Grid.toRows)
private def box18909_5_gram201_run0 : Option (Grid 12) := box18909_5_gram201_run0Rows.map Grid.ofRows
private theorem box18909_5_gram201_run0_eq : (box18909_5_gram200_left.bind (run row18909Orientation.signs 20 0x42966453639265326391423163906194649392536052502163902130321021535491539143919031)) = box18909_5_gram201_run0 := by decide +kernel

private theorem box18909_5_gram201_run : box18909_5_gram200_left.bind (run row18909Orientation.signs 20 0x42966453639265326391423163906194649392536052502163902130321021535491539143919031) = box18909_5_gram201_run0 :=
  box18909_5_gram201_run0_eq

def box18909_5_gram201 : Tree 12 := .close 20 0x42966453639265326391423163906194649392536052502163902130321021535491539143919031
private theorem box18909_5_gram201_checked : box18909_5_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram200_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram201_run (by decide +kernel)

private def box18909_5_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram200_right.bind (run row18909Orientation.signs 7 0x6593905150414031639054914391))).map Grid.toRows)
private def box18909_5_gram202_run0 : Option (Grid 12) := box18909_5_gram202_run0Rows.map Grid.ofRows
private theorem box18909_5_gram202_run0_eq : (box18909_5_gram200_right.bind (run row18909Orientation.signs 7 0x6593905150414031639054914391)) = box18909_5_gram202_run0 := by decide +kernel

private theorem box18909_5_gram202_run : box18909_5_gram200_right.bind (run row18909Orientation.signs 7 0x6593905150414031639054914391) = box18909_5_gram202_run0 :=
  box18909_5_gram202_run0_eq

private def box18909_5_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram202_run0 0 0 3 9 (-54049981301891) false).map Grid.toRows)
private def box18909_5_gram202_left : Option (Grid 12) := box18909_5_gram202_leftRows.map Grid.ofRows
private theorem box18909_5_gram202_left_eq : splitChild? row18909Orientation.signs box18909_5_gram202_run0 0 0 3 9 (-54049981301891) false = box18909_5_gram202_left := by decide +kernel

private def box18909_5_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram202_run0 0 0 3 9 (-54049981301891) true).map Grid.toRows)
private def box18909_5_gram202_right : Option (Grid 12) := box18909_5_gram202_rightRows.map Grid.ofRows
private theorem box18909_5_gram202_right_eq : splitChild? row18909Orientation.signs box18909_5_gram202_run0 0 0 3 9 (-54049981301891) true = box18909_5_gram202_right := by decide +kernel

private def box18909_5_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram202_left.bind (run row18909Orientation.signs 16 0x5042504142314031432121303210429664539253215365326391539143916390))).map Grid.toRows)
private def box18909_5_gram203_run0 : Option (Grid 12) := box18909_5_gram203_run0Rows.map Grid.ofRows
private theorem box18909_5_gram203_run0_eq : (box18909_5_gram202_left.bind (run row18909Orientation.signs 16 0x5042504142314031432121303210429664539253215365326391539143916390)) = box18909_5_gram203_run0 := by decide +kernel

private theorem box18909_5_gram203_run : box18909_5_gram202_left.bind (run row18909Orientation.signs 16 0x5042504142314031432121303210429664539253215365326391539143916390) = box18909_5_gram203_run0 :=
  box18909_5_gram203_run0_eq

def box18909_5_gram203 : Tree 12 := .close 16 0x5042504142314031432121303210429664539253215365326391539143916390
private theorem box18909_5_gram203_checked : box18909_5_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram202_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram203_run (by decide +kernel)

private def box18909_5_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram202_right.bind (run row18909Orientation.signs 14 0x91656194645361526532639163903290619464939253439190316390))).map Grid.toRows)
private def box18909_5_gram204_run0 : Option (Grid 12) := box18909_5_gram204_run0Rows.map Grid.ofRows
private theorem box18909_5_gram204_run0_eq : (box18909_5_gram202_right.bind (run row18909Orientation.signs 14 0x91656194645361526532639163903290619464939253439190316390)) = box18909_5_gram204_run0 := by decide +kernel

private theorem box18909_5_gram204_run : box18909_5_gram202_right.bind (run row18909Orientation.signs 14 0x91656194645361526532639163903290619464939253439190316390) = box18909_5_gram204_run0 :=
  box18909_5_gram204_run0_eq

def box18909_5_gram204 : Tree 12 := .close 14 0x91656194645361526532639163903290619464939253439190316390
private theorem box18909_5_gram204_checked : box18909_5_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram202_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram204_run (by decide +kernel)

def box18909_5_gram202 : Tree 12 := .split 7 0x6593905150414031639054914391 3 9 (-54049981301891) box18909_5_gram203 box18909_5_gram204
private theorem box18909_5_gram202_checked : box18909_5_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram200_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram202_run box18909_5_gram202_left_eq box18909_5_gram202_right_eq box18909_5_gram203_checked box18909_5_gram204_checked

def box18909_5_gram200 : Tree 12 := .split 1 0x6593 1 9 (95813112385910) box18909_5_gram201 box18909_5_gram202
private theorem box18909_5_gram200_checked : box18909_5_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram199_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram200_run box18909_5_gram200_left_eq box18909_5_gram200_right_eq box18909_5_gram201_checked box18909_5_gram202_checked

private def box18909_5_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram199_right.bind (run row18909Orientation.signs 12 0xa195a971a195a971653263906395a1956593925372539051))).map Grid.toRows)
private def box18909_5_gram205_run0 : Option (Grid 12) := box18909_5_gram205_run0Rows.map Grid.ofRows
private theorem box18909_5_gram205_run0_eq : (box18909_5_gram199_right.bind (run row18909Orientation.signs 12 0xa195a971a195a971653263906395a1956593925372539051)) = box18909_5_gram205_run0 := by decide +kernel

private theorem box18909_5_gram205_run : box18909_5_gram199_right.bind (run row18909Orientation.signs 12 0xa195a971a195a971653263906395a1956593925372539051) = box18909_5_gram205_run0 :=
  box18909_5_gram205_run0_eq

private def box18909_5_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram205_run0 0 0 1 9 (95813112385910) false).map Grid.toRows)
private def box18909_5_gram205_left : Option (Grid 12) := box18909_5_gram205_leftRows.map Grid.ofRows
private theorem box18909_5_gram205_left_eq : splitChild? row18909Orientation.signs box18909_5_gram205_run0 0 0 1 9 (95813112385910) false = box18909_5_gram205_left := by decide +kernel

private def box18909_5_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram205_run0 0 0 1 9 (95813112385910) true).map Grid.toRows)
private def box18909_5_gram205_right : Option (Grid 12) := box18909_5_gram205_rightRows.map Grid.ofRows
private theorem box18909_5_gram205_right_eq : splitChild? row18909Orientation.signs box18909_5_gram205_run0 0 0 1 9 (95813112385910) true = box18909_5_gram205_right := by decide +kernel

private def box18909_5_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram205_left.bind (run row18909Orientation.signs 24 0x934292413241423143212130321042962196619464539253615265326390923021303210219392535491539143919031))).map Grid.toRows)
private def box18909_5_gram206_run0 : Option (Grid 12) := box18909_5_gram206_run0Rows.map Grid.ofRows
private theorem box18909_5_gram206_run0_eq : (box18909_5_gram205_left.bind (run row18909Orientation.signs 24 0x934292413241423143212130321042962196619464539253615265326390923021303210219392535491539143919031)) = box18909_5_gram206_run0 := by decide +kernel

private theorem box18909_5_gram206_run : box18909_5_gram205_left.bind (run row18909Orientation.signs 24 0x934292413241423143212130321042962196619464539253615265326390923021303210219392535491539143919031) = box18909_5_gram206_run0 :=
  box18909_5_gram206_run0_eq

def box18909_5_gram206 : Tree 12 := .close 24 0x934292413241423143212130321042962196619464539253615265326390923021303210219392535491539143919031
private theorem box18909_5_gram206_checked : box18909_5_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram205_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram206_run (by decide +kernel)

private def box18909_5_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram205_right.bind (run row18909Orientation.signs 32 0x54325341324154214321213032104296219692a561946453615265326391a971a271724021304296a195619464539253653272a174916391a971a2514231403163903290a195619471937093645354914391a97190519031))).map Grid.toRows)
private def box18909_5_gram207_run0 : Option (Grid 12) := box18909_5_gram207_run0Rows.map Grid.ofRows
private theorem box18909_5_gram207_run0_eq : (box18909_5_gram205_right.bind (run row18909Orientation.signs 32 0x54325341324154214321213032104296219692a561946453615265326391a971a271724021304296a195619464539253653272a174916391a971a2514231403163903290a195619471937093645354914391a97190519031)) = box18909_5_gram207_run0 := by decide +kernel

private def box18909_5_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram207_run0.bind (run row18909Orientation.signs 12 0x54325341324154214321213032104296219692a561946453))).map Grid.toRows)
private def box18909_5_gram207_run32 : Option (Grid 12) := box18909_5_gram207_run32Rows.map Grid.ofRows
private theorem box18909_5_gram207_run32_eq : (box18909_5_gram207_run0.bind (run row18909Orientation.signs 12 0x54325341324154214321213032104296219692a561946453)) = box18909_5_gram207_run32 := by decide +kernel

private theorem box18909_5_gram207_run : box18909_5_gram205_right.bind (run row18909Orientation.signs 44 0x54325341324154214321213032104296219692a561946453615265326391a971a271724021304296a195619464539253653272a174916391a971a2514231403163903290a195619471937093645354914391a97190519031) = box18909_5_gram207_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x54325341324154214321213032104296219692a561946453615265326391a971a271724021304296a195619464539253653272a174916391a971a2514231403163903290a195619471937093645354914391a97190519031 box18909_5_gram207_run0_eq (box18909_5_gram207_run32_eq)

def box18909_5_gram207 : Tree 12 := .close 44 0x54325341324154214321213032104296219692a561946453615265326391a971a271724021304296a195619464539253653272a174916391a971a2514231403163903290a195619471937093645354914391a97190519031
private theorem box18909_5_gram207_checked : box18909_5_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram205_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram207_run (by decide +kernel)

def box18909_5_gram205 : Tree 12 := .split 12 0xa195a971a195a971653263906395a1956593925372539051 1 9 (95813112385910) box18909_5_gram206 box18909_5_gram207
private theorem box18909_5_gram205_checked : box18909_5_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram199_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram205_run box18909_5_gram205_left_eq box18909_5_gram205_right_eq box18909_5_gram206_checked box18909_5_gram207_checked

def box18909_5_gram199 : Tree 12 := .split 2 0x72939031 5 9 (110499533305501) box18909_5_gram200 box18909_5_gram205
private theorem box18909_5_gram199_checked : box18909_5_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram198_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram199_run box18909_5_gram199_left_eq box18909_5_gram199_right_eq box18909_5_gram200_checked box18909_5_gram205_checked

private def box18909_5_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram198_right.bind (run row18909Orientation.signs 32 0x43212130321042962194645363926532639192314231213032104296619464932193639292316390213032109253605290515021213032106593219392532130321021939253213032102193925343919031))).map Grid.toRows)
private def box18909_5_gram208_run0 : Option (Grid 12) := box18909_5_gram208_run0Rows.map Grid.ofRows
private theorem box18909_5_gram208_run0_eq : (box18909_5_gram198_right.bind (run row18909Orientation.signs 32 0x43212130321042962194645363926532639192314231213032104296619464932193639292316390213032109253605290515021213032106593219392532130321021939253213032102193925343919031)) = box18909_5_gram208_run0 := by decide +kernel

private def box18909_5_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram208_run0.bind (run row18909Orientation.signs 9 0x432121303210429621946453639265326391))).map Grid.toRows)
private def box18909_5_gram208_run32 : Option (Grid 12) := box18909_5_gram208_run32Rows.map Grid.ofRows
private theorem box18909_5_gram208_run32_eq : (box18909_5_gram208_run0.bind (run row18909Orientation.signs 9 0x432121303210429621946453639265326391)) = box18909_5_gram208_run32 := by decide +kernel

private theorem box18909_5_gram208_run : box18909_5_gram198_right.bind (run row18909Orientation.signs 41 0x43212130321042962194645363926532639192314231213032104296619464932193639292316390213032109253605290515021213032106593219392532130321021939253213032102193925343919031) = box18909_5_gram208_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x43212130321042962194645363926532639192314231213032104296619464932193639292316390213032109253605290515021213032106593219392532130321021939253213032102193925343919031 box18909_5_gram208_run0_eq (box18909_5_gram208_run32_eq)

def box18909_5_gram208 : Tree 12 := .close 41 0x43212130321042962194645363926532639192314231213032104296619464932193639292316390213032109253605290515021213032106593219392532130321021939253213032102193925343919031
private theorem box18909_5_gram208_checked : box18909_5_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram198_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram208_run (by decide +kernel)

def box18909_5_gram198 : Tree 12 := .split 3 0x439561945491 3 9 (-42361172280489) box18909_5_gram199 box18909_5_gram208
private theorem box18909_5_gram198_checked : box18909_5_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram197_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram198_run box18909_5_gram198_left_eq box18909_5_gram198_right_eq box18909_5_gram199_checked box18909_5_gram208_checked

private def box18909_5_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram197_right.bind (run row18909Orientation.signs 11 0x91747491435190519174749154919174749143717194))).map Grid.toRows)
private def box18909_5_gram209_run0 : Option (Grid 12) := box18909_5_gram209_run0Rows.map Grid.ofRows
private theorem box18909_5_gram209_run0_eq : (box18909_5_gram197_right.bind (run row18909Orientation.signs 11 0x91747491435190519174749154919174749143717194)) = box18909_5_gram209_run0 := by decide +kernel

private theorem box18909_5_gram209_run : box18909_5_gram197_right.bind (run row18909Orientation.signs 11 0x91747491435190519174749154919174749143717194) = box18909_5_gram209_run0 :=
  box18909_5_gram209_run0_eq

private def box18909_5_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram209_run0 0 0 3 9 (-42361172280489) false).map Grid.toRows)
private def box18909_5_gram209_left : Option (Grid 12) := box18909_5_gram209_leftRows.map Grid.ofRows
private theorem box18909_5_gram209_left_eq : splitChild? row18909Orientation.signs box18909_5_gram209_run0 0 0 3 9 (-42361172280489) false = box18909_5_gram209_left := by decide +kernel

private def box18909_5_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram209_run0 0 0 3 9 (-42361172280489) true).map Grid.toRows)
private def box18909_5_gram209_right : Option (Grid 12) := box18909_5_gram209_rightRows.map Grid.ofRows
private theorem box18909_5_gram209_right_eq : splitChild? row18909Orientation.signs box18909_5_gram209_run0 0 0 3 9 (-42361172280489) true = box18909_5_gram209_right := by decide +kernel

private def box18909_5_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram209_left.bind (run row18909Orientation.signs 3 0x439190316390))).map Grid.toRows)
private def box18909_5_gram210_run0 : Option (Grid 12) := box18909_5_gram210_run0Rows.map Grid.ofRows
private theorem box18909_5_gram210_run0_eq : (box18909_5_gram209_left.bind (run row18909Orientation.signs 3 0x439190316390)) = box18909_5_gram210_run0 := by decide +kernel

private theorem box18909_5_gram210_run : box18909_5_gram209_left.bind (run row18909Orientation.signs 3 0x439190316390) = box18909_5_gram210_run0 :=
  box18909_5_gram210_run0_eq

private def box18909_5_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram210_run0 0 0 5 9 (110499533305501) false).map Grid.toRows)
private def box18909_5_gram210_left : Option (Grid 12) := box18909_5_gram210_leftRows.map Grid.ofRows
private theorem box18909_5_gram210_left_eq : splitChild? row18909Orientation.signs box18909_5_gram210_run0 0 0 5 9 (110499533305501) false = box18909_5_gram210_left := by decide +kernel

private def box18909_5_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram210_run0 0 0 5 9 (110499533305501) true).map Grid.toRows)
private def box18909_5_gram210_right : Option (Grid 12) := box18909_5_gram210_rightRows.map Grid.ofRows
private theorem box18909_5_gram210_right_eq : splitChild? row18909Orientation.signs box18909_5_gram210_run0 0 0 5 9 (110499533305501) true = box18909_5_gram210_right := by decide +kernel

private def box18909_5_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram210_left.bind (run row18909Orientation.signs 29 0x54212130542032104296219661942194509364536152653263914231403163904296619464536092653243516390639565939253549153919051))).map Grid.toRows)
private def box18909_5_gram211_run0 : Option (Grid 12) := box18909_5_gram211_run0Rows.map Grid.ofRows
private theorem box18909_5_gram211_run0_eq : (box18909_5_gram210_left.bind (run row18909Orientation.signs 29 0x54212130542032104296219661942194509364536152653263914231403163904296619464536092653243516390639565939253549153919051)) = box18909_5_gram211_run0 := by decide +kernel

private theorem box18909_5_gram211_run : box18909_5_gram210_left.bind (run row18909Orientation.signs 29 0x54212130542032104296219661942194509364536152653263914231403163904296619464536092653243516390639565939253549153919051) = box18909_5_gram211_run0 :=
  box18909_5_gram211_run0_eq

def box18909_5_gram211 : Tree 12 := .close 29 0x54212130542032104296219661942194509364536152653263914231403163904296619464536092653243516390639565939253549153919051
private theorem box18909_5_gram211_checked : box18909_5_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram210_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram211_run (by decide +kernel)

private def box18909_5_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram210_right.bind (run row18909Orientation.signs 8 0x61946453653263906395659354919051))).map Grid.toRows)
private def box18909_5_gram212_run0 : Option (Grid 12) := box18909_5_gram212_run0Rows.map Grid.ofRows
private theorem box18909_5_gram212_run0_eq : (box18909_5_gram210_right.bind (run row18909Orientation.signs 8 0x61946453653263906395659354919051)) = box18909_5_gram212_run0 := by decide +kernel

private theorem box18909_5_gram212_run : box18909_5_gram210_right.bind (run row18909Orientation.signs 8 0x61946453653263906395659354919051) = box18909_5_gram212_run0 :=
  box18909_5_gram212_run0_eq

private def box18909_5_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram212_run0 0 0 3 9 (-54049981301891) false).map Grid.toRows)
private def box18909_5_gram212_left : Option (Grid 12) := box18909_5_gram212_leftRows.map Grid.ofRows
private theorem box18909_5_gram212_left_eq : splitChild? row18909Orientation.signs box18909_5_gram212_run0 0 0 3 9 (-54049981301891) false = box18909_5_gram212_left := by decide +kernel

private def box18909_5_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram212_run0 0 0 3 9 (-54049981301891) true).map Grid.toRows)
private def box18909_5_gram212_right : Option (Grid 12) := box18909_5_gram212_rightRows.map Grid.ofRows
private theorem box18909_5_gram212_right_eq : splitChild? row18909Orientation.signs box18909_5_gram212_run0 0 0 3 9 (-54049981301891) true = box18909_5_gram212_right := by decide +kernel

private def box18909_5_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram212_left.bind (run row18909Orientation.signs 23 0x54212130542032104296219450939263645365326391403163904296619464539253425365326391539143919031))).map Grid.toRows)
private def box18909_5_gram213_run0 : Option (Grid 12) := box18909_5_gram213_run0Rows.map Grid.ofRows
private theorem box18909_5_gram213_run0_eq : (box18909_5_gram212_left.bind (run row18909Orientation.signs 23 0x54212130542032104296219450939263645365326391403163904296619464539253425365326391539143919031)) = box18909_5_gram213_run0 := by decide +kernel

private theorem box18909_5_gram213_run : box18909_5_gram212_left.bind (run row18909Orientation.signs 23 0x54212130542032104296219450939263645365326391403163904296619464539253425365326391539143919031) = box18909_5_gram213_run0 :=
  box18909_5_gram213_run0_eq

def box18909_5_gram213 : Tree 12 := .close 23 0x54212130542032104296219450939263645365326391403163904296619464539253425365326391539143919031
private theorem box18909_5_gram213_checked : box18909_5_gram213.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram212_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram213_run (by decide +kernel)

private def box18909_5_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram212_right.bind (run row18909Orientation.signs 22 0x1052504240314321213032104296219464539253653263914231329042966194645392536532439190316390))).map Grid.toRows)
private def box18909_5_gram214_run0 : Option (Grid 12) := box18909_5_gram214_run0Rows.map Grid.ofRows
private theorem box18909_5_gram214_run0_eq : (box18909_5_gram212_right.bind (run row18909Orientation.signs 22 0x1052504240314321213032104296219464539253653263914231329042966194645392536532439190316390)) = box18909_5_gram214_run0 := by decide +kernel

private theorem box18909_5_gram214_run : box18909_5_gram212_right.bind (run row18909Orientation.signs 22 0x1052504240314321213032104296219464539253653263914231329042966194645392536532439190316390) = box18909_5_gram214_run0 :=
  box18909_5_gram214_run0_eq

def box18909_5_gram214 : Tree 12 := .close 22 0x1052504240314321213032104296219464539253653263914231329042966194645392536532439190316390
private theorem box18909_5_gram214_checked : box18909_5_gram214.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram212_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram214_run (by decide +kernel)

def box18909_5_gram212 : Tree 12 := .split 8 0x61946453653263906395659354919051 3 9 (-54049981301891) box18909_5_gram213 box18909_5_gram214
private theorem box18909_5_gram212_checked : box18909_5_gram212.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram210_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram212_run box18909_5_gram212_left_eq box18909_5_gram212_right_eq box18909_5_gram213_checked box18909_5_gram214_checked

def box18909_5_gram210 : Tree 12 := .split 3 0x439190316390 5 9 (110499533305501) box18909_5_gram211 box18909_5_gram212
private theorem box18909_5_gram210_checked : box18909_5_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram209_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram210_run box18909_5_gram210_left_eq box18909_5_gram210_right_eq box18909_5_gram211_checked box18909_5_gram212_checked

private def box18909_5_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram209_right.bind (run row18909Orientation.signs 3 0x403143919031))).map Grid.toRows)
private def box18909_5_gram215_run0 : Option (Grid 12) := box18909_5_gram215_run0Rows.map Grid.ofRows
private theorem box18909_5_gram215_run0_eq : (box18909_5_gram209_right.bind (run row18909Orientation.signs 3 0x403143919031)) = box18909_5_gram215_run0 := by decide +kernel

private theorem box18909_5_gram215_run : box18909_5_gram209_right.bind (run row18909Orientation.signs 3 0x403143919031) = box18909_5_gram215_run0 :=
  box18909_5_gram215_run0_eq

private def box18909_5_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram215_run0 0 0 5 9 (110499533305501) false).map Grid.toRows)
private def box18909_5_gram215_left : Option (Grid 12) := box18909_5_gram215_leftRows.map Grid.ofRows
private theorem box18909_5_gram215_left_eq : splitChild? row18909Orientation.signs box18909_5_gram215_run0 0 0 5 9 (110499533305501) false = box18909_5_gram215_left := by decide +kernel

private def box18909_5_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram215_run0 0 0 5 9 (110499533305501) true).map Grid.toRows)
private def box18909_5_gram215_right : Option (Grid 12) := box18909_5_gram215_rightRows.map Grid.ofRows
private theorem box18909_5_gram215_right_eq : splitChild? row18909Orientation.signs box18909_5_gram215_run0 0 0 5 9 (110499533305501) true = box18909_5_gram215_right := by decide +kernel

private def box18909_5_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram215_left.bind (run row18909Orientation.signs 26 0x21949264649264326391647132414231329092402130321042962196619464936193639242316390329092536092329092539051))).map Grid.toRows)
private def box18909_5_gram216_run0 : Option (Grid 12) := box18909_5_gram216_run0Rows.map Grid.ofRows
private theorem box18909_5_gram216_run0_eq : (box18909_5_gram215_left.bind (run row18909Orientation.signs 26 0x21949264649264326391647132414231329092402130321042962196619464936193639242316390329092536092329092539051)) = box18909_5_gram216_run0 := by decide +kernel

private theorem box18909_5_gram216_run : box18909_5_gram215_left.bind (run row18909Orientation.signs 26 0x21949264649264326391647132414231329092402130321042962196619464936193639242316390329092536092329092539051) = box18909_5_gram216_run0 :=
  box18909_5_gram216_run0_eq

def box18909_5_gram216 : Tree 12 := .close 26 0x21949264649264326391647132414231329092402130321042962196619464936193639242316390329092536092329092539051
private theorem box18909_5_gram216_checked : box18909_5_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram215_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram216_run (by decide +kernel)

private def box18909_5_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram215_right.bind (run row18909Orientation.signs 7 0x6092925332906395925354919051))).map Grid.toRows)
private def box18909_5_gram217_run0 : Option (Grid 12) := box18909_5_gram217_run0Rows.map Grid.ofRows
private theorem box18909_5_gram217_run0_eq : (box18909_5_gram215_right.bind (run row18909Orientation.signs 7 0x6092925332906395925354919051)) = box18909_5_gram217_run0 := by decide +kernel

private theorem box18909_5_gram217_run : box18909_5_gram215_right.bind (run row18909Orientation.signs 7 0x6092925332906395925354919051) = box18909_5_gram217_run0 :=
  box18909_5_gram217_run0_eq

private def box18909_5_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram217_run0 0 0 3 9 (-30672363259088) false).map Grid.toRows)
private def box18909_5_gram217_left : Option (Grid 12) := box18909_5_gram217_leftRows.map Grid.ofRows
private theorem box18909_5_gram217_left_eq : splitChild? row18909Orientation.signs box18909_5_gram217_run0 0 0 3 9 (-30672363259088) false = box18909_5_gram217_left := by decide +kernel

private def box18909_5_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram217_run0 0 0 3 9 (-30672363259088) true).map Grid.toRows)
private def box18909_5_gram217_right : Option (Grid 12) := box18909_5_gram217_rightRows.map Grid.ofRows
private theorem box18909_5_gram217_right_eq : splitChild? row18909Orientation.signs box18909_5_gram217_run0 0 0 3 9 (-30672363259088) true = box18909_5_gram217_right := by decide +kernel

private def box18909_5_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram217_left.bind (run row18909Orientation.signs 26 0x92412130321042962194645392536532639142316390213042966194645360926532639032906395659392536092439190313290))).map Grid.toRows)
private def box18909_5_gram218_run0 : Option (Grid 12) := box18909_5_gram218_run0Rows.map Grid.ofRows
private theorem box18909_5_gram218_run0_eq : (box18909_5_gram217_left.bind (run row18909Orientation.signs 26 0x92412130321042962194645392536532639142316390213042966194645360926532639032906395659392536092439190313290)) = box18909_5_gram218_run0 := by decide +kernel

private theorem box18909_5_gram218_run : box18909_5_gram217_left.bind (run row18909Orientation.signs 26 0x92412130321042962194645392536532639142316390213042966194645360926532639032906395659392536092439190313290) = box18909_5_gram218_run0 :=
  box18909_5_gram218_run0_eq

def box18909_5_gram218 : Tree 12 := .close 26 0x92412130321042962194645392536532639142316390213042966194645360926532639032906395659392536092439190313290
private theorem box18909_5_gram218_checked : box18909_5_gram218.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram217_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram218_run (by decide +kernel)

private def box18909_5_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram217_right.bind (run row18909Orientation.signs 27 0x429664539253639263914231639021303210619465932193645392536092639032902130321065932193925360924391903163903290))).map Grid.toRows)
private def box18909_5_gram219_run0 : Option (Grid 12) := box18909_5_gram219_run0Rows.map Grid.ofRows
private theorem box18909_5_gram219_run0_eq : (box18909_5_gram217_right.bind (run row18909Orientation.signs 27 0x429664539253639263914231639021303210619465932193645392536092639032902130321065932193925360924391903163903290)) = box18909_5_gram219_run0 := by decide +kernel

private theorem box18909_5_gram219_run : box18909_5_gram217_right.bind (run row18909Orientation.signs 27 0x429664539253639263914231639021303210619465932193645392536092639032902130321065932193925360924391903163903290) = box18909_5_gram219_run0 :=
  box18909_5_gram219_run0_eq

def box18909_5_gram219 : Tree 12 := .close 27 0x429664539253639263914231639021303210619465932193645392536092639032902130321065932193925360924391903163903290
private theorem box18909_5_gram219_checked : box18909_5_gram219.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram217_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram219_run (by decide +kernel)

def box18909_5_gram217 : Tree 12 := .split 7 0x6092925332906395925354919051 3 9 (-30672363259088) box18909_5_gram218 box18909_5_gram219
private theorem box18909_5_gram217_checked : box18909_5_gram217.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram215_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram217_run box18909_5_gram217_left_eq box18909_5_gram217_right_eq box18909_5_gram218_checked box18909_5_gram219_checked

def box18909_5_gram215 : Tree 12 := .split 3 0x403143919031 5 9 (110499533305501) box18909_5_gram216 box18909_5_gram217
private theorem box18909_5_gram215_checked : box18909_5_gram215.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram209_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram215_run box18909_5_gram215_left_eq box18909_5_gram215_right_eq box18909_5_gram216_checked box18909_5_gram217_checked

def box18909_5_gram209 : Tree 12 := .split 11 0x91747491435190519174749154919174749143717194 3 9 (-42361172280489) box18909_5_gram210 box18909_5_gram215
private theorem box18909_5_gram209_checked : box18909_5_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram197_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram209_run box18909_5_gram209_left_eq box18909_5_gram209_right_eq box18909_5_gram210_checked box18909_5_gram215_checked

def box18909_5_gram197 : Tree 12 := .split 1 0x9051 1 9 (110426758263171) box18909_5_gram198 box18909_5_gram209
private theorem box18909_5_gram197_checked : box18909_5_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram185_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram197_run box18909_5_gram197_left_eq box18909_5_gram197_right_eq box18909_5_gram198_checked box18909_5_gram209_checked

def box18909_5_gram185 : Tree 12 := .split 0 0x0 5 9 (92181634401681) box18909_5_gram186 box18909_5_gram197
theorem box18909_5_gram185_checked : box18909_5_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram165_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram185_run box18909_5_gram185_left_eq box18909_5_gram185_right_eq box18909_5_gram186_checked box18909_5_gram197_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
