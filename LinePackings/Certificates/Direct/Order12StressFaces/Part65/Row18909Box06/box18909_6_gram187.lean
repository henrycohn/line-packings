module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_6_gram187_run : box18909_6_gram169_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram169_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram169_right

private def box18909_6_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram169_right 0 0 5 9 (93349245035687) false).map Grid.toRows)
private def box18909_6_gram187_left : Option (Grid 12) := box18909_6_gram187_leftRows.map Grid.ofRows
private theorem box18909_6_gram187_left_eq : splitChild? row18909Orientation.signs box18909_6_gram169_right 0 0 5 9 (93349245035687) false = box18909_6_gram187_left := by decide +kernel

private def box18909_6_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram169_right 0 0 5 9 (93349245035687) true).map Grid.toRows)
private def box18909_6_gram187_right : Option (Grid 12) := box18909_6_gram187_rightRows.map Grid.ofRows
private theorem box18909_6_gram187_right_eq : splitChild? row18909Orientation.signs box18909_6_gram169_right 0 0 5 9 (93349245035687) true = box18909_6_gram187_right := by decide +kernel

private def box18909_6_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram187_left.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_6_gram188_run0 : Option (Grid 12) := box18909_6_gram188_run0Rows.map Grid.ofRows
private theorem box18909_6_gram188_run0_eq : (box18909_6_gram187_left.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_6_gram188_run0 := by decide +kernel

private theorem box18909_6_gram188_run : box18909_6_gram187_left.bind (run row18909Orientation.signs 2 0x43955491) = box18909_6_gram188_run0 :=
  box18909_6_gram188_run0_eq

private def box18909_6_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram188_run0 0 0 1 9 (110322208471749) false).map Grid.toRows)
private def box18909_6_gram188_left : Option (Grid 12) := box18909_6_gram188_leftRows.map Grid.ofRows
private theorem box18909_6_gram188_left_eq : splitChild? row18909Orientation.signs box18909_6_gram188_run0 0 0 1 9 (110322208471749) false = box18909_6_gram188_left := by decide +kernel

private def box18909_6_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram188_run0 0 0 1 9 (110322208471749) true).map Grid.toRows)
private def box18909_6_gram188_right : Option (Grid 12) := box18909_6_gram188_rightRows.map Grid.ofRows
private theorem box18909_6_gram188_right_eq : splitChild? row18909Orientation.signs box18909_6_gram188_run0 0 0 1 9 (110322208471749) true = box18909_6_gram188_right := by decide +kernel

private def box18909_6_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram188_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_6_gram189_run0 : Option (Grid 12) := box18909_6_gram189_run0Rows.map Grid.ofRows
private theorem box18909_6_gram189_run0_eq : (box18909_6_gram188_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_6_gram189_run0 := by decide +kernel

private theorem box18909_6_gram189_run : box18909_6_gram188_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_6_gram189_run0 :=
  box18909_6_gram189_run0_eq

private def box18909_6_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram189_run0 0 0 3 9 (-43352836386112) false).map Grid.toRows)
private def box18909_6_gram189_left : Option (Grid 12) := box18909_6_gram189_leftRows.map Grid.ofRows
private theorem box18909_6_gram189_left_eq : splitChild? row18909Orientation.signs box18909_6_gram189_run0 0 0 3 9 (-43352836386112) false = box18909_6_gram189_left := by decide +kernel

private def box18909_6_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram189_run0 0 0 3 9 (-43352836386112) true).map Grid.toRows)
private def box18909_6_gram189_right : Option (Grid 12) := box18909_6_gram189_rightRows.map Grid.ofRows
private theorem box18909_6_gram189_right_eq : splitChild? row18909Orientation.signs box18909_6_gram189_run0 0 0 3 9 (-43352836386112) true = box18909_6_gram189_right := by decide +kernel

private theorem box18909_6_gram190_run : box18909_6_gram189_left.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram189_left :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram189_left

private def box18909_6_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram189_left 0 0 5 9 (75364528846224) false).map Grid.toRows)
private def box18909_6_gram190_left : Option (Grid 12) := box18909_6_gram190_leftRows.map Grid.ofRows
private theorem box18909_6_gram190_left_eq : splitChild? row18909Orientation.signs box18909_6_gram189_left 0 0 5 9 (75364528846224) false = box18909_6_gram190_left := by decide +kernel

private def box18909_6_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram189_left 0 0 5 9 (75364528846224) true).map Grid.toRows)
private def box18909_6_gram190_right : Option (Grid 12) := box18909_6_gram190_rightRows.map Grid.ofRows
private theorem box18909_6_gram190_right_eq : splitChild? row18909Orientation.signs box18909_6_gram189_left 0 0 5 9 (75364528846224) true = box18909_6_gram190_right := by decide +kernel

private def box18909_6_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram190_left.bind (run row18909Orientation.signs 17 0x91656194645361526532659163916194649361936392639060924395925354919051))).map Grid.toRows)
private def box18909_6_gram191_run0 : Option (Grid 12) := box18909_6_gram191_run0Rows.map Grid.ofRows
private theorem box18909_6_gram191_run0_eq : (box18909_6_gram190_left.bind (run row18909Orientation.signs 17 0x91656194645361526532659163916194649361936392639060924395925354919051)) = box18909_6_gram191_run0 := by decide +kernel

private theorem box18909_6_gram191_run : box18909_6_gram190_left.bind (run row18909Orientation.signs 17 0x91656194645361526532659163916194649361936392639060924395925354919051) = box18909_6_gram191_run0 :=
  box18909_6_gram191_run0_eq

def box18909_6_gram191 : Tree 12 := .close 17 0x91656194645361526532659163916194649361936392639060924395925354919051
private theorem box18909_6_gram191_checked : box18909_6_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram190_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram191_run (by decide +kernel)

private def box18909_6_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram190_right.bind (run row18909Orientation.signs 5 0x65936390609292539051))).map Grid.toRows)
private def box18909_6_gram192_run0 : Option (Grid 12) := box18909_6_gram192_run0Rows.map Grid.ofRows
private theorem box18909_6_gram192_run0_eq : (box18909_6_gram190_right.bind (run row18909Orientation.signs 5 0x65936390609292539051)) = box18909_6_gram192_run0 := by decide +kernel

private theorem box18909_6_gram192_run : box18909_6_gram190_right.bind (run row18909Orientation.signs 5 0x65936390609292539051) = box18909_6_gram192_run0 :=
  box18909_6_gram192_run0_eq

private def box18909_6_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram192_run0 0 0 1 9 (96043300232773) false).map Grid.toRows)
private def box18909_6_gram192_left : Option (Grid 12) := box18909_6_gram192_leftRows.map Grid.ofRows
private theorem box18909_6_gram192_left_eq : splitChild? row18909Orientation.signs box18909_6_gram192_run0 0 0 1 9 (96043300232773) false = box18909_6_gram192_left := by decide +kernel

private def box18909_6_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram192_run0 0 0 1 9 (96043300232773) true).map Grid.toRows)
private def box18909_6_gram192_right : Option (Grid 12) := box18909_6_gram192_rightRows.map Grid.ofRows
private theorem box18909_6_gram192_right_eq : splitChild? row18909Orientation.signs box18909_6_gram192_run0 0 0 1 9 (96043300232773) true = box18909_6_gram192_right := by decide +kernel

private def box18909_6_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram192_left.bind (run row18909Orientation.signs 16 0x4321213032104296219661946453639261526532639163906194649343919051))).map Grid.toRows)
private def box18909_6_gram193_run0 : Option (Grid 12) := box18909_6_gram193_run0Rows.map Grid.ofRows
private theorem box18909_6_gram193_run0_eq : (box18909_6_gram192_left.bind (run row18909Orientation.signs 16 0x4321213032104296219661946453639261526532639163906194649343919051)) = box18909_6_gram193_run0 := by decide +kernel

private theorem box18909_6_gram193_run : box18909_6_gram192_left.bind (run row18909Orientation.signs 16 0x4321213032104296219661946453639261526532639163906194649343919051) = box18909_6_gram193_run0 :=
  box18909_6_gram193_run0_eq

def box18909_6_gram193 : Tree 12 := .close 16 0x4321213032104296219661946453639261526532639163906194649343919051
private theorem box18909_6_gram193_checked : box18909_6_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram192_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram193_run (by decide +kernel)

private def box18909_6_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram192_right.bind (run row18909Orientation.signs 17 0x31202196619565946194619364536392653263916194645392535491639153914391))).map Grid.toRows)
private def box18909_6_gram194_run0 : Option (Grid 12) := box18909_6_gram194_run0Rows.map Grid.ofRows
private theorem box18909_6_gram194_run0_eq : (box18909_6_gram192_right.bind (run row18909Orientation.signs 17 0x31202196619565946194619364536392653263916194645392535491639153914391)) = box18909_6_gram194_run0 := by decide +kernel

private theorem box18909_6_gram194_run : box18909_6_gram192_right.bind (run row18909Orientation.signs 17 0x31202196619565946194619364536392653263916194645392535491639153914391) = box18909_6_gram194_run0 :=
  box18909_6_gram194_run0_eq

def box18909_6_gram194 : Tree 12 := .close 17 0x31202196619565946194619364536392653263916194645392535491639153914391
private theorem box18909_6_gram194_checked : box18909_6_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram192_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram194_run (by decide +kernel)

def box18909_6_gram192 : Tree 12 := .split 5 0x65936390609292539051 1 9 (96043300232773) box18909_6_gram193 box18909_6_gram194
private theorem box18909_6_gram192_checked : box18909_6_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram190_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram192_run box18909_6_gram192_left_eq box18909_6_gram192_right_eq box18909_6_gram193_checked box18909_6_gram194_checked

def box18909_6_gram190 : Tree 12 := .split 0 0x0 5 9 (75364528846224) box18909_6_gram191 box18909_6_gram192
private theorem box18909_6_gram190_checked : box18909_6_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram189_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram190_run box18909_6_gram190_left_eq box18909_6_gram190_right_eq box18909_6_gram191_checked box18909_6_gram192_checked

private def box18909_6_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram189_right.bind (run row18909Orientation.signs 2 0x92534391))).map Grid.toRows)
private def box18909_6_gram195_run0 : Option (Grid 12) := box18909_6_gram195_run0Rows.map Grid.ofRows
private theorem box18909_6_gram195_run0_eq : (box18909_6_gram189_right.bind (run row18909Orientation.signs 2 0x92534391)) = box18909_6_gram195_run0 := by decide +kernel

private theorem box18909_6_gram195_run : box18909_6_gram189_right.bind (run row18909Orientation.signs 2 0x92534391) = box18909_6_gram195_run0 :=
  box18909_6_gram195_run0_eq

private def box18909_6_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram195_run0 0 0 5 9 (75364528846224) false).map Grid.toRows)
private def box18909_6_gram195_left : Option (Grid 12) := box18909_6_gram195_leftRows.map Grid.ofRows
private theorem box18909_6_gram195_left_eq : splitChild? row18909Orientation.signs box18909_6_gram195_run0 0 0 5 9 (75364528846224) false = box18909_6_gram195_left := by decide +kernel

private def box18909_6_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram195_run0 0 0 5 9 (75364528846224) true).map Grid.toRows)
private def box18909_6_gram195_right : Option (Grid 12) := box18909_6_gram195_rightRows.map Grid.ofRows
private theorem box18909_6_gram195_right_eq : splitChild? row18909Orientation.signs box18909_6_gram195_run0 0 0 5 9 (75364528846224) true = box18909_6_gram195_right := by decide +kernel

private def box18909_6_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram195_left.bind (run row18909Orientation.signs 23 0x91636392936291626152653265916391926192413241423121303210429621966194649361936392639092539051))).map Grid.toRows)
private def box18909_6_gram196_run0 : Option (Grid 12) := box18909_6_gram196_run0Rows.map Grid.ofRows
private theorem box18909_6_gram196_run0_eq : (box18909_6_gram195_left.bind (run row18909Orientation.signs 23 0x91636392936291626152653265916391926192413241423121303210429621966194649361936392639092539051)) = box18909_6_gram196_run0 := by decide +kernel

private theorem box18909_6_gram196_run : box18909_6_gram195_left.bind (run row18909Orientation.signs 23 0x91636392936291626152653265916391926192413241423121303210429621966194649361936392639092539051) = box18909_6_gram196_run0 :=
  box18909_6_gram196_run0_eq

def box18909_6_gram196 : Tree 12 := .close 23 0x91636392936291626152653265916391926192413241423121303210429621966194649361936392639092539051
private theorem box18909_6_gram196_checked : box18909_6_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram195_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram196_run (by decide +kernel)

private def box18909_6_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram195_right.bind (run row18909Orientation.signs 20 0x91626152914265326391924132414231213032104296219661946493619363926390925360929051))).map Grid.toRows)
private def box18909_6_gram197_run0 : Option (Grid 12) := box18909_6_gram197_run0Rows.map Grid.ofRows
private theorem box18909_6_gram197_run0_eq : (box18909_6_gram195_right.bind (run row18909Orientation.signs 20 0x91626152914265326391924132414231213032104296219661946493619363926390925360929051)) = box18909_6_gram197_run0 := by decide +kernel

private theorem box18909_6_gram197_run : box18909_6_gram195_right.bind (run row18909Orientation.signs 20 0x91626152914265326391924132414231213032104296219661946493619363926390925360929051) = box18909_6_gram197_run0 :=
  box18909_6_gram197_run0_eq

def box18909_6_gram197 : Tree 12 := .close 20 0x91626152914265326391924132414231213032104296219661946493619363926390925360929051
private theorem box18909_6_gram197_checked : box18909_6_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram195_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram197_run (by decide +kernel)

def box18909_6_gram195 : Tree 12 := .split 2 0x92534391 5 9 (75364528846224) box18909_6_gram196 box18909_6_gram197
private theorem box18909_6_gram195_checked : box18909_6_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram189_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram195_run box18909_6_gram195_left_eq box18909_6_gram195_right_eq box18909_6_gram196_checked box18909_6_gram197_checked

def box18909_6_gram189 : Tree 12 := .split 1 0x6194 3 9 (-43352836386112) box18909_6_gram190 box18909_6_gram195
private theorem box18909_6_gram189_checked : box18909_6_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram188_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram189_run box18909_6_gram189_left_eq box18909_6_gram189_right_eq box18909_6_gram190_checked box18909_6_gram195_checked

private def box18909_6_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram188_right.bind (run row18909Orientation.signs 6 0x917474915491719491747491))).map Grid.toRows)
private def box18909_6_gram198_run0 : Option (Grid 12) := box18909_6_gram198_run0Rows.map Grid.ofRows
private theorem box18909_6_gram198_run0_eq : (box18909_6_gram188_right.bind (run row18909Orientation.signs 6 0x917474915491719491747491)) = box18909_6_gram198_run0 := by decide +kernel

private theorem box18909_6_gram198_run : box18909_6_gram188_right.bind (run row18909Orientation.signs 6 0x917474915491719491747491) = box18909_6_gram198_run0 :=
  box18909_6_gram198_run0_eq

private def box18909_6_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram198_run0 0 0 3 9 (-43352836386112) false).map Grid.toRows)
private def box18909_6_gram198_left : Option (Grid 12) := box18909_6_gram198_leftRows.map Grid.ofRows
private theorem box18909_6_gram198_left_eq : splitChild? row18909Orientation.signs box18909_6_gram198_run0 0 0 3 9 (-43352836386112) false = box18909_6_gram198_left := by decide +kernel

private def box18909_6_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram198_run0 0 0 3 9 (-43352836386112) true).map Grid.toRows)
private def box18909_6_gram198_right : Option (Grid 12) := box18909_6_gram198_rightRows.map Grid.ofRows
private theorem box18909_6_gram198_right_eq : splitChild? row18909Orientation.signs box18909_6_gram198_run0 0 0 3 9 (-43352836386112) true = box18909_6_gram198_right := by decide +kernel

private def box18909_6_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram198_left.bind (run row18909Orientation.signs 23 0x95415420429664939253639240316390321092532153609243519051503121303210925321535491539143919531))).map Grid.toRows)
private def box18909_6_gram199_run0 : Option (Grid 12) := box18909_6_gram199_run0Rows.map Grid.ofRows
private theorem box18909_6_gram199_run0_eq : (box18909_6_gram198_left.bind (run row18909Orientation.signs 23 0x95415420429664939253639240316390321092532153609243519051503121303210925321535491539143919531)) = box18909_6_gram199_run0 := by decide +kernel

private theorem box18909_6_gram199_run : box18909_6_gram198_left.bind (run row18909Orientation.signs 23 0x95415420429664939253639240316390321092532153609243519051503121303210925321535491539143919531) = box18909_6_gram199_run0 :=
  box18909_6_gram199_run0_eq

def box18909_6_gram199 : Tree 12 := .close 23 0x95415420429664939253639240316390321092532153609243519051503121303210925321535491539143919531
private theorem box18909_6_gram199_checked : box18909_6_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram198_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram199_run (by decide +kernel)

private def box18909_6_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram198_right.bind (run row18909Orientation.signs 16 0x4296926364536532639161946593649363924231639060929051925353914391))).map Grid.toRows)
private def box18909_6_gram200_run0 : Option (Grid 12) := box18909_6_gram200_run0Rows.map Grid.ofRows
private theorem box18909_6_gram200_run0_eq : (box18909_6_gram198_right.bind (run row18909Orientation.signs 16 0x4296926364536532639161946593649363924231639060929051925353914391)) = box18909_6_gram200_run0 := by decide +kernel

private theorem box18909_6_gram200_run : box18909_6_gram198_right.bind (run row18909Orientation.signs 16 0x4296926364536532639161946593649363924231639060929051925353914391) = box18909_6_gram200_run0 :=
  box18909_6_gram200_run0_eq

def box18909_6_gram200 : Tree 12 := .close 16 0x4296926364536532639161946593649363924231639060929051925353914391
private theorem box18909_6_gram200_checked : box18909_6_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram198_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram200_run (by decide +kernel)

def box18909_6_gram198 : Tree 12 := .split 6 0x917474915491719491747491 3 9 (-43352836386112) box18909_6_gram199 box18909_6_gram200
private theorem box18909_6_gram198_checked : box18909_6_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram188_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram198_run box18909_6_gram198_left_eq box18909_6_gram198_right_eq box18909_6_gram199_checked box18909_6_gram200_checked

def box18909_6_gram188 : Tree 12 := .split 2 0x43955491 1 9 (110322208471749) box18909_6_gram189 box18909_6_gram198
private theorem box18909_6_gram188_checked : box18909_6_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram187_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram188_run box18909_6_gram188_left_eq box18909_6_gram188_right_eq box18909_6_gram189_checked box18909_6_gram198_checked

private def box18909_6_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram187_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_6_gram201_run0 : Option (Grid 12) := box18909_6_gram201_run0Rows.map Grid.ofRows
private theorem box18909_6_gram201_run0_eq : (box18909_6_gram187_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_6_gram201_run0 := by decide +kernel

private theorem box18909_6_gram201_run : box18909_6_gram187_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_6_gram201_run0 :=
  box18909_6_gram201_run0_eq

private def box18909_6_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram201_run0 0 0 1 9 (110619794915045) false).map Grid.toRows)
private def box18909_6_gram201_left : Option (Grid 12) := box18909_6_gram201_leftRows.map Grid.ofRows
private theorem box18909_6_gram201_left_eq : splitChild? row18909Orientation.signs box18909_6_gram201_run0 0 0 1 9 (110619794915045) false = box18909_6_gram201_left := by decide +kernel

private def box18909_6_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram201_run0 0 0 1 9 (110619794915045) true).map Grid.toRows)
private def box18909_6_gram201_right : Option (Grid 12) := box18909_6_gram201_rightRows.map Grid.ofRows
private theorem box18909_6_gram201_right_eq : splitChild? row18909Orientation.signs box18909_6_gram201_run0 0 0 1 9 (110619794915045) true = box18909_6_gram201_right := by decide +kernel

private def box18909_6_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram201_left.bind (run row18909Orientation.signs 3 0x439561945491))).map Grid.toRows)
private def box18909_6_gram202_run0 : Option (Grid 12) := box18909_6_gram202_run0Rows.map Grid.ofRows
private theorem box18909_6_gram202_run0_eq : (box18909_6_gram201_left.bind (run row18909Orientation.signs 3 0x439561945491)) = box18909_6_gram202_run0 := by decide +kernel

private theorem box18909_6_gram202_run : box18909_6_gram201_left.bind (run row18909Orientation.signs 3 0x439561945491) = box18909_6_gram202_run0 :=
  box18909_6_gram202_run0_eq

private def box18909_6_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram202_run0 0 0 3 9 (-43352836386112) false).map Grid.toRows)
private def box18909_6_gram202_left : Option (Grid 12) := box18909_6_gram202_leftRows.map Grid.ofRows
private theorem box18909_6_gram202_left_eq : splitChild? row18909Orientation.signs box18909_6_gram202_run0 0 0 3 9 (-43352836386112) false = box18909_6_gram202_left := by decide +kernel

private def box18909_6_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram202_run0 0 0 3 9 (-43352836386112) true).map Grid.toRows)
private def box18909_6_gram202_right : Option (Grid 12) := box18909_6_gram202_rightRows.map Grid.ofRows
private theorem box18909_6_gram202_right_eq : splitChild? row18909Orientation.signs box18909_6_gram202_run0 0 0 3 9 (-43352836386112) true = box18909_6_gram202_right := by decide +kernel

private def box18909_6_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram202_left.bind (run row18909Orientation.signs 3 0x659363909031))).map Grid.toRows)
private def box18909_6_gram203_run0 : Option (Grid 12) := box18909_6_gram203_run0Rows.map Grid.ofRows
private theorem box18909_6_gram203_run0_eq : (box18909_6_gram202_left.bind (run row18909Orientation.signs 3 0x659363909031)) = box18909_6_gram203_run0 := by decide +kernel

private theorem box18909_6_gram203_run : box18909_6_gram202_left.bind (run row18909Orientation.signs 3 0x659363909031) = box18909_6_gram203_run0 :=
  box18909_6_gram203_run0_eq

private def box18909_6_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram203_run0 0 0 5 9 (111333961225150) false).map Grid.toRows)
private def box18909_6_gram203_left : Option (Grid 12) := box18909_6_gram203_leftRows.map Grid.ofRows
private theorem box18909_6_gram203_left_eq : splitChild? row18909Orientation.signs box18909_6_gram203_run0 0 0 5 9 (111333961225150) false = box18909_6_gram203_left := by decide +kernel

private def box18909_6_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram203_run0 0 0 5 9 (111333961225150) true).map Grid.toRows)
private def box18909_6_gram203_right : Option (Grid 12) := box18909_6_gram203_rightRows.map Grid.ofRows
private theorem box18909_6_gram203_right_eq : splitChild? row18909Orientation.signs box18909_6_gram203_run0 0 0 5 9 (111333961225150) true = box18909_6_gram203_right := by decide +kernel

private def box18909_6_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram203_left.bind (run row18909Orientation.signs 2 0x63959253))).map Grid.toRows)
private def box18909_6_gram204_run0 : Option (Grid 12) := box18909_6_gram204_run0Rows.map Grid.ofRows
private theorem box18909_6_gram204_run0_eq : (box18909_6_gram203_left.bind (run row18909Orientation.signs 2 0x63959253)) = box18909_6_gram204_run0 := by decide +kernel

private theorem box18909_6_gram204_run : box18909_6_gram203_left.bind (run row18909Orientation.signs 2 0x63959253) = box18909_6_gram204_run0 :=
  box18909_6_gram204_run0_eq

private def box18909_6_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram204_run0 0 0 1 9 (96192093454421) false).map Grid.toRows)
private def box18909_6_gram204_left : Option (Grid 12) := box18909_6_gram204_leftRows.map Grid.ofRows
private theorem box18909_6_gram204_left_eq : splitChild? row18909Orientation.signs box18909_6_gram204_run0 0 0 1 9 (96192093454421) false = box18909_6_gram204_left := by decide +kernel

private def box18909_6_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram204_run0 0 0 1 9 (96192093454421) true).map Grid.toRows)
private def box18909_6_gram204_right : Option (Grid 12) := box18909_6_gram204_rightRows.map Grid.ofRows
private theorem box18909_6_gram204_right_eq : splitChild? row18909Orientation.signs box18909_6_gram204_run0 0 0 1 9 (96192093454421) true = box18909_6_gram204_right := by decide +kernel

private def box18909_6_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram204_left.bind (run row18909Orientation.signs 27 0x432121303210429621966194645392536152653263916390321061946493215360529051502163902130321021535491539143919031))).map Grid.toRows)
private def box18909_6_gram205_run0 : Option (Grid 12) := box18909_6_gram205_run0Rows.map Grid.ofRows
private theorem box18909_6_gram205_run0_eq : (box18909_6_gram204_left.bind (run row18909Orientation.signs 27 0x432121303210429621966194645392536152653263916390321061946493215360529051502163902130321021535491539143919031)) = box18909_6_gram205_run0 := by decide +kernel

private theorem box18909_6_gram205_run : box18909_6_gram204_left.bind (run row18909Orientation.signs 27 0x432121303210429621966194645392536152653263916390321061946493215360529051502163902130321021535491539143919031) = box18909_6_gram205_run0 :=
  box18909_6_gram205_run0_eq

def box18909_6_gram205 : Tree 12 := .close 27 0x432121303210429621966194645392536152653263916390321061946493215360529051502163902130321021535491539143919031
private theorem box18909_6_gram205_checked : box18909_6_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram204_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram205_run (by decide +kernel)

private def box18909_6_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram204_right.bind (run row18909Orientation.signs 7 0x6052905150414231403154914391))).map Grid.toRows)
private def box18909_6_gram206_run0 : Option (Grid 12) := box18909_6_gram206_run0Rows.map Grid.ofRows
private theorem box18909_6_gram206_run0_eq : (box18909_6_gram204_right.bind (run row18909Orientation.signs 7 0x6052905150414231403154914391)) = box18909_6_gram206_run0 := by decide +kernel

private theorem box18909_6_gram206_run : box18909_6_gram204_right.bind (run row18909Orientation.signs 7 0x6052905150414231403154914391) = box18909_6_gram206_run0 :=
  box18909_6_gram206_run0_eq

private def box18909_6_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram206_run0 0 0 3 9 (-54997200536179) false).map Grid.toRows)
private def box18909_6_gram206_left : Option (Grid 12) := box18909_6_gram206_leftRows.map Grid.ofRows
private theorem box18909_6_gram206_left_eq : splitChild? row18909Orientation.signs box18909_6_gram206_run0 0 0 3 9 (-54997200536179) false = box18909_6_gram206_left := by decide +kernel

private def box18909_6_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram206_run0 0 0 3 9 (-54997200536179) true).map Grid.toRows)
private def box18909_6_gram206_right : Option (Grid 12) := box18909_6_gram206_rightRows.map Grid.ofRows
private theorem box18909_6_gram206_right_eq : splitChild? row18909Orientation.signs box18909_6_gram206_run0 0 0 3 9 (-54997200536179) true = box18909_6_gram206_right := by decide +kernel

private def box18909_6_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram206_left.bind (run row18909Orientation.signs 32 0x5064605465935093645340536392609243525342504265325432639153414031432163903290924021303210429661946453925321536532639153914391903163903290))).map Grid.toRows)
private def box18909_6_gram207_run0 : Option (Grid 12) := box18909_6_gram207_run0Rows.map Grid.ofRows
private theorem box18909_6_gram207_run0_eq : (box18909_6_gram206_left.bind (run row18909Orientation.signs 32 0x5064605465935093645340536392609243525342504265325432639153414031432163903290924021303210429661946453925321536532639153914391903163903290)) = box18909_6_gram207_run0 := by decide +kernel

private def box18909_6_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram207_run0.bind (run row18909Orientation.signs 2 0x50646054))).map Grid.toRows)
private def box18909_6_gram207_run32 : Option (Grid 12) := box18909_6_gram207_run32Rows.map Grid.ofRows
private theorem box18909_6_gram207_run32_eq : (box18909_6_gram207_run0.bind (run row18909Orientation.signs 2 0x50646054)) = box18909_6_gram207_run32 := by decide +kernel

private theorem box18909_6_gram207_run : box18909_6_gram206_left.bind (run row18909Orientation.signs 34 0x5064605465935093645340536392609243525342504265325432639153414031432163903290924021303210429661946453925321536532639153914391903163903290) = box18909_6_gram207_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x5064605465935093645340536392609243525342504265325432639153414031432163903290924021303210429661946453925321536532639153914391903163903290 box18909_6_gram207_run0_eq (box18909_6_gram207_run32_eq)

def box18909_6_gram207 : Tree 12 := .close 34 0x5064605465935093645340536392609243525342504265325432639153414031432163903290924021303210429661946453925321536532639153914391903163903290
private theorem box18909_6_gram207_checked : box18909_6_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram206_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram207_run (by decide +kernel)

private def box18909_6_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram206_right.bind (run row18909Orientation.signs 19 0x2196619591656194645392536152653263916390329061946453925365325391903163903290))).map Grid.toRows)
private def box18909_6_gram208_run0 : Option (Grid 12) := box18909_6_gram208_run0Rows.map Grid.ofRows
private theorem box18909_6_gram208_run0_eq : (box18909_6_gram206_right.bind (run row18909Orientation.signs 19 0x2196619591656194645392536152653263916390329061946453925365325391903163903290)) = box18909_6_gram208_run0 := by decide +kernel

private theorem box18909_6_gram208_run : box18909_6_gram206_right.bind (run row18909Orientation.signs 19 0x2196619591656194645392536152653263916390329061946453925365325391903163903290) = box18909_6_gram208_run0 :=
  box18909_6_gram208_run0_eq

def box18909_6_gram208 : Tree 12 := .close 19 0x2196619591656194645392536152653263916390329061946453925365325391903163903290
private theorem box18909_6_gram208_checked : box18909_6_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram206_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram208_run (by decide +kernel)

def box18909_6_gram206 : Tree 12 := .split 7 0x6052905150414231403154914391 3 9 (-54997200536179) box18909_6_gram207 box18909_6_gram208
private theorem box18909_6_gram206_checked : box18909_6_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram204_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram206_run box18909_6_gram206_left_eq box18909_6_gram206_right_eq box18909_6_gram207_checked box18909_6_gram208_checked

def box18909_6_gram204 : Tree 12 := .split 2 0x63959253 1 9 (96192093454421) box18909_6_gram205 box18909_6_gram206
private theorem box18909_6_gram204_checked : box18909_6_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram203_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram204_run box18909_6_gram204_left_eq box18909_6_gram204_right_eq box18909_6_gram205_checked box18909_6_gram206_checked

private def box18909_6_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram203_right.bind (run row18909Orientation.signs 4 0x6532639592539051))).map Grid.toRows)
private def box18909_6_gram209_run0 : Option (Grid 12) := box18909_6_gram209_run0Rows.map Grid.ofRows
private theorem box18909_6_gram209_run0_eq : (box18909_6_gram203_right.bind (run row18909Orientation.signs 4 0x6532639592539051)) = box18909_6_gram209_run0 := by decide +kernel

private theorem box18909_6_gram209_run : box18909_6_gram203_right.bind (run row18909Orientation.signs 4 0x6532639592539051) = box18909_6_gram209_run0 :=
  box18909_6_gram209_run0_eq

private def box18909_6_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram209_run0 0 0 1 9 (96192093454421) false).map Grid.toRows)
private def box18909_6_gram209_left : Option (Grid 12) := box18909_6_gram209_leftRows.map Grid.ofRows
private theorem box18909_6_gram209_left_eq : splitChild? row18909Orientation.signs box18909_6_gram209_run0 0 0 1 9 (96192093454421) false = box18909_6_gram209_left := by decide +kernel

private def box18909_6_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram209_run0 0 0 1 9 (96192093454421) true).map Grid.toRows)
private def box18909_6_gram209_right : Option (Grid 12) := box18909_6_gram209_rightRows.map Grid.ofRows
private theorem box18909_6_gram209_right_eq : splitChild? row18909Orientation.signs box18909_6_gram209_run0 0 0 1 9 (96192093454421) true = box18909_6_gram209_right := by decide +kernel

private def box18909_6_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram209_left.bind (run row18909Orientation.signs 32 0x2165619465932193926363926152634265326432639142314321639021303210429661942193645392536052653250216390923021303210219392535491539143919031))).map Grid.toRows)
private def box18909_6_gram210_run0 : Option (Grid 12) := box18909_6_gram210_run0Rows.map Grid.ofRows
private theorem box18909_6_gram210_run0_eq : (box18909_6_gram209_left.bind (run row18909Orientation.signs 32 0x2165619465932193926363926152634265326432639142314321639021303210429661942193645392536052653250216390923021303210219392535491539143919031)) = box18909_6_gram210_run0 := by decide +kernel

private def box18909_6_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram210_run0.bind (run row18909Orientation.signs 2 0x21656194))).map Grid.toRows)
private def box18909_6_gram210_run32 : Option (Grid 12) := box18909_6_gram210_run32Rows.map Grid.ofRows
private theorem box18909_6_gram210_run32_eq : (box18909_6_gram210_run0.bind (run row18909Orientation.signs 2 0x21656194)) = box18909_6_gram210_run32 := by decide +kernel

private theorem box18909_6_gram210_run : box18909_6_gram209_left.bind (run row18909Orientation.signs 34 0x2165619465932193926363926152634265326432639142314321639021303210429661942193645392536052653250216390923021303210219392535491539143919031) = box18909_6_gram210_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x2165619465932193926363926152634265326432639142314321639021303210429661942193645392536052653250216390923021303210219392535491539143919031 box18909_6_gram210_run0_eq (box18909_6_gram210_run32_eq)

def box18909_6_gram210 : Tree 12 := .close 34 0x2165619465932193926363926152634265326432639142314321639021303210429661942193645392536052653250216390923021303210219392535491539143919031
private theorem box18909_6_gram210_checked : box18909_6_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram209_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram210_run (by decide +kernel)

private def box18909_6_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram209_right.bind (run row18909Orientation.signs 30 0x605260426591423160314031632143215021213032104296219661946453925361526532639161946453653263916390329061946453549143919031))).map Grid.toRows)
private def box18909_6_gram211_run0 : Option (Grid 12) := box18909_6_gram211_run0Rows.map Grid.ofRows
private theorem box18909_6_gram211_run0_eq : (box18909_6_gram209_right.bind (run row18909Orientation.signs 30 0x605260426591423160314031632143215021213032104296219661946453925361526532639161946453653263916390329061946453549143919031)) = box18909_6_gram211_run0 := by decide +kernel

private theorem box18909_6_gram211_run : box18909_6_gram209_right.bind (run row18909Orientation.signs 30 0x605260426591423160314031632143215021213032104296219661946453925361526532639161946453653263916390329061946453549143919031) = box18909_6_gram211_run0 :=
  box18909_6_gram211_run0_eq

def box18909_6_gram211 : Tree 12 := .close 30 0x605260426591423160314031632143215021213032104296219661946453925361526532639161946453653263916390329061946453549143919031
private theorem box18909_6_gram211_checked : box18909_6_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram209_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram211_run (by decide +kernel)

def box18909_6_gram209 : Tree 12 := .split 4 0x6532639592539051 1 9 (96192093454421) box18909_6_gram210 box18909_6_gram211
private theorem box18909_6_gram209_checked : box18909_6_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram203_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram209_run box18909_6_gram209_left_eq box18909_6_gram209_right_eq box18909_6_gram210_checked box18909_6_gram211_checked

def box18909_6_gram203 : Tree 12 := .split 3 0x659363909031 5 9 (111333961225150) box18909_6_gram204 box18909_6_gram209
private theorem box18909_6_gram203_checked : box18909_6_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram202_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram203_run box18909_6_gram203_left_eq box18909_6_gram203_right_eq box18909_6_gram204_checked box18909_6_gram209_checked

private def box18909_6_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram202_right.bind (run row18909Orientation.signs 6 0x213032102193925343919031))).map Grid.toRows)
private def box18909_6_gram212_run0 : Option (Grid 12) := box18909_6_gram212_run0Rows.map Grid.ofRows
private theorem box18909_6_gram212_run0_eq : (box18909_6_gram202_right.bind (run row18909Orientation.signs 6 0x213032102193925343919031)) = box18909_6_gram212_run0 := by decide +kernel

private theorem box18909_6_gram212_run : box18909_6_gram202_right.bind (run row18909Orientation.signs 6 0x213032102193925343919031) = box18909_6_gram212_run0 :=
  box18909_6_gram212_run0_eq

private def box18909_6_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram212_run0 0 0 5 9 (111333961225150) false).map Grid.toRows)
private def box18909_6_gram212_left : Option (Grid 12) := box18909_6_gram212_leftRows.map Grid.ofRows
private theorem box18909_6_gram212_left_eq : splitChild? row18909Orientation.signs box18909_6_gram212_run0 0 0 5 9 (111333961225150) false = box18909_6_gram212_left := by decide +kernel

private def box18909_6_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram212_run0 0 0 5 9 (111333961225150) true).map Grid.toRows)
private def box18909_6_gram212_right : Option (Grid 12) := box18909_6_gram212_rightRows.map Grid.ofRows
private theorem box18909_6_gram212_right_eq : splitChild? row18909Orientation.signs box18909_6_gram212_run0 0 0 5 9 (111333961225150) true = box18909_6_gram212_right := by decide +kernel

private def box18909_6_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram212_left.bind (run row18909Orientation.signs 19 0x4321213032104296219661946493619363924231639021303210219392536052539150213210))).map Grid.toRows)
private def box18909_6_gram213_run0 : Option (Grid 12) := box18909_6_gram213_run0Rows.map Grid.ofRows
private theorem box18909_6_gram213_run0_eq : (box18909_6_gram212_left.bind (run row18909Orientation.signs 19 0x4321213032104296219661946493619363924231639021303210219392536052539150213210)) = box18909_6_gram213_run0 := by decide +kernel

private theorem box18909_6_gram213_run : box18909_6_gram212_left.bind (run row18909Orientation.signs 19 0x4321213032104296219661946493619363924231639021303210219392536052539150213210) = box18909_6_gram213_run0 :=
  box18909_6_gram213_run0_eq

def box18909_6_gram213 : Tree 12 := .close 19 0x4321213032104296219661946493619363924231639021303210219392536052539150213210
private theorem box18909_6_gram213_checked : box18909_6_gram213.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram212_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram213_run (by decide +kernel)

private def box18909_6_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram212_right.bind (run row18909Orientation.signs 11 0x42966493639292314231639021303210219392535391))).map Grid.toRows)
private def box18909_6_gram214_run0 : Option (Grid 12) := box18909_6_gram214_run0Rows.map Grid.ofRows
private theorem box18909_6_gram214_run0_eq : (box18909_6_gram212_right.bind (run row18909Orientation.signs 11 0x42966493639292314231639021303210219392535391)) = box18909_6_gram214_run0 := by decide +kernel

private theorem box18909_6_gram214_run : box18909_6_gram212_right.bind (run row18909Orientation.signs 11 0x42966493639292314231639021303210219392535391) = box18909_6_gram214_run0 :=
  box18909_6_gram214_run0_eq

def box18909_6_gram214 : Tree 12 := .close 11 0x42966493639292314231639021303210219392535391
private theorem box18909_6_gram214_checked : box18909_6_gram214.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram212_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram214_run (by decide +kernel)

def box18909_6_gram212 : Tree 12 := .split 6 0x213032102193925343919031 5 9 (111333961225150) box18909_6_gram213 box18909_6_gram214
private theorem box18909_6_gram212_checked : box18909_6_gram212.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram202_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram212_run box18909_6_gram212_left_eq box18909_6_gram212_right_eq box18909_6_gram213_checked box18909_6_gram214_checked

def box18909_6_gram202 : Tree 12 := .split 3 0x439561945491 3 9 (-43352836386112) box18909_6_gram203 box18909_6_gram212
private theorem box18909_6_gram202_checked : box18909_6_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram201_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram202_run box18909_6_gram202_left_eq box18909_6_gram202_right_eq box18909_6_gram203_checked box18909_6_gram212_checked

private def box18909_6_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram201_right.bind (run row18909Orientation.signs 18 0x917474919174749143519051423191747491917474915491435191747491549143717194))).map Grid.toRows)
private def box18909_6_gram215_run0 : Option (Grid 12) := box18909_6_gram215_run0Rows.map Grid.ofRows
private theorem box18909_6_gram215_run0_eq : (box18909_6_gram201_right.bind (run row18909Orientation.signs 18 0x917474919174749143519051423191747491917474915491435191747491549143717194)) = box18909_6_gram215_run0 := by decide +kernel

private theorem box18909_6_gram215_run : box18909_6_gram201_right.bind (run row18909Orientation.signs 18 0x917474919174749143519051423191747491917474915491435191747491549143717194) = box18909_6_gram215_run0 :=
  box18909_6_gram215_run0_eq

private def box18909_6_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram215_run0 0 0 3 9 (-43352836386112) false).map Grid.toRows)
private def box18909_6_gram215_left : Option (Grid 12) := box18909_6_gram215_leftRows.map Grid.ofRows
private theorem box18909_6_gram215_left_eq : splitChild? row18909Orientation.signs box18909_6_gram215_run0 0 0 3 9 (-43352836386112) false = box18909_6_gram215_left := by decide +kernel

private def box18909_6_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram215_run0 0 0 3 9 (-43352836386112) true).map Grid.toRows)
private def box18909_6_gram215_right : Option (Grid 12) := box18909_6_gram215_rightRows.map Grid.ofRows
private theorem box18909_6_gram215_right_eq : splitChild? row18909Orientation.signs box18909_6_gram215_run0 0 0 3 9 (-43352836386112) true = box18909_6_gram215_right := by decide +kernel

private def box18909_6_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram215_left.bind (run row18909Orientation.signs 3 0x439190316390))).map Grid.toRows)
private def box18909_6_gram216_run0 : Option (Grid 12) := box18909_6_gram216_run0Rows.map Grid.ofRows
private theorem box18909_6_gram216_run0_eq : (box18909_6_gram215_left.bind (run row18909Orientation.signs 3 0x439190316390)) = box18909_6_gram216_run0 := by decide +kernel

private theorem box18909_6_gram216_run : box18909_6_gram215_left.bind (run row18909Orientation.signs 3 0x439190316390) = box18909_6_gram216_run0 :=
  box18909_6_gram216_run0_eq

private def box18909_6_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram216_run0 0 0 5 9 (111333961225150) false).map Grid.toRows)
private def box18909_6_gram216_left : Option (Grid 12) := box18909_6_gram216_leftRows.map Grid.ofRows
private theorem box18909_6_gram216_left_eq : splitChild? row18909Orientation.signs box18909_6_gram216_run0 0 0 5 9 (111333961225150) false = box18909_6_gram216_left := by decide +kernel

private def box18909_6_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram216_run0 0 0 5 9 (111333961225150) true).map Grid.toRows)
private def box18909_6_gram216_right : Option (Grid 12) := box18909_6_gram216_rightRows.map Grid.ofRows
private theorem box18909_6_gram216_right_eq : splitChild? row18909Orientation.signs box18909_6_gram216_run0 0 0 5 9 (111333961225150) true = box18909_6_gram216_right := by decide +kernel

private def box18909_6_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram216_left.bind (run row18909Orientation.signs 27 0x542121305420321042962196619464539253615265326391423140316390619464536052653243515031639063956593549153919051))).map Grid.toRows)
private def box18909_6_gram217_run0 : Option (Grid 12) := box18909_6_gram217_run0Rows.map Grid.ofRows
private theorem box18909_6_gram217_run0_eq : (box18909_6_gram216_left.bind (run row18909Orientation.signs 27 0x542121305420321042962196619464539253615265326391423140316390619464536052653243515031639063956593549153919051)) = box18909_6_gram217_run0 := by decide +kernel

private theorem box18909_6_gram217_run : box18909_6_gram216_left.bind (run row18909Orientation.signs 27 0x542121305420321042962196619464539253615265326391423140316390619464536052653243515031639063956593549153919051) = box18909_6_gram217_run0 :=
  box18909_6_gram217_run0_eq

def box18909_6_gram217 : Tree 12 := .close 27 0x542121305420321042962196619464539253615265326391423140316390619464536052653243515031639063956593549153919051
private theorem box18909_6_gram217_checked : box18909_6_gram217.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram216_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram217_run (by decide +kernel)

private def box18909_6_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram216_right.bind (run row18909Orientation.signs 32 0x5421213054203210429621949253647192614231403143215021213032104296619421947693645361526532639142966194645365326391619464536532639063956593925354919051))).map Grid.toRows)
private def box18909_6_gram218_run0 : Option (Grid 12) := box18909_6_gram218_run0Rows.map Grid.ofRows
private theorem box18909_6_gram218_run0_eq : (box18909_6_gram216_right.bind (run row18909Orientation.signs 32 0x5421213054203210429621949253647192614231403143215021213032104296619421947693645361526532639142966194645365326391619464536532639063956593925354919051)) = box18909_6_gram218_run0 := by decide +kernel

private def box18909_6_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram218_run0.bind (run row18909Orientation.signs 5 0x54212130542032104296))).map Grid.toRows)
private def box18909_6_gram218_run32 : Option (Grid 12) := box18909_6_gram218_run32Rows.map Grid.ofRows
private theorem box18909_6_gram218_run32_eq : (box18909_6_gram218_run0.bind (run row18909Orientation.signs 5 0x54212130542032104296)) = box18909_6_gram218_run32 := by decide +kernel

private theorem box18909_6_gram218_run : box18909_6_gram216_right.bind (run row18909Orientation.signs 37 0x5421213054203210429621949253647192614231403143215021213032104296619421947693645361526532639142966194645365326391619464536532639063956593925354919051) = box18909_6_gram218_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x5421213054203210429621949253647192614231403143215021213032104296619421947693645361526532639142966194645365326391619464536532639063956593925354919051 box18909_6_gram218_run0_eq (box18909_6_gram218_run32_eq)

def box18909_6_gram218 : Tree 12 := .close 37 0x5421213054203210429621949253647192614231403143215021213032104296619421947693645361526532639142966194645365326391619464536532639063956593925354919051
private theorem box18909_6_gram218_checked : box18909_6_gram218.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram216_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram218_run (by decide +kernel)

def box18909_6_gram216 : Tree 12 := .split 3 0x439190316390 5 9 (111333961225150) box18909_6_gram217 box18909_6_gram218
private theorem box18909_6_gram216_checked : box18909_6_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram215_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram216_run box18909_6_gram216_left_eq box18909_6_gram216_right_eq box18909_6_gram217_checked box18909_6_gram218_checked

private def box18909_6_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram215_right.bind (run row18909Orientation.signs 3 0x403143919031))).map Grid.toRows)
private def box18909_6_gram219_run0 : Option (Grid 12) := box18909_6_gram219_run0Rows.map Grid.ofRows
private theorem box18909_6_gram219_run0_eq : (box18909_6_gram215_right.bind (run row18909Orientation.signs 3 0x403143919031)) = box18909_6_gram219_run0 := by decide +kernel

private theorem box18909_6_gram219_run : box18909_6_gram215_right.bind (run row18909Orientation.signs 3 0x403143919031) = box18909_6_gram219_run0 :=
  box18909_6_gram219_run0_eq

private def box18909_6_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram219_run0 0 0 5 9 (111333961225150) false).map Grid.toRows)
private def box18909_6_gram219_left : Option (Grid 12) := box18909_6_gram219_leftRows.map Grid.ofRows
private theorem box18909_6_gram219_left_eq : splitChild? row18909Orientation.signs box18909_6_gram219_run0 0 0 5 9 (111333961225150) false = box18909_6_gram219_left := by decide +kernel

private def box18909_6_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram219_run0 0 0 5 9 (111333961225150) true).map Grid.toRows)
private def box18909_6_gram219_right : Option (Grid 12) := box18909_6_gram219_rightRows.map Grid.ofRows
private theorem box18909_6_gram219_right_eq : splitChild? row18909Orientation.signs box18909_6_gram219_run0 0 0 5 9 (111333961225150) true = box18909_6_gram219_right := by decide +kernel

private def box18909_6_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram219_left.bind (run row18909Orientation.signs 30 0x619591656194619364536392653263913290924042966194649392536392905142315021639032902130925321536092905150413290925354919051))).map Grid.toRows)
private def box18909_6_gram220_run0 : Option (Grid 12) := box18909_6_gram220_run0Rows.map Grid.ofRows
private theorem box18909_6_gram220_run0_eq : (box18909_6_gram219_left.bind (run row18909Orientation.signs 30 0x619591656194619364536392653263913290924042966194649392536392905142315021639032902130925321536092905150413290925354919051)) = box18909_6_gram220_run0 := by decide +kernel

private theorem box18909_6_gram220_run : box18909_6_gram219_left.bind (run row18909Orientation.signs 30 0x619591656194619364536392653263913290924042966194649392536392905142315021639032902130925321536092905150413290925354919051) = box18909_6_gram220_run0 :=
  box18909_6_gram220_run0_eq

def box18909_6_gram220 : Tree 12 := .close 30 0x619591656194619364536392653263913290924042966194649392536392905142315021639032902130925321536092905150413290925354919051
private theorem box18909_6_gram220_checked : box18909_6_gram220.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram219_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram220_run (by decide +kernel)

private def box18909_6_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram219_right.bind (run row18909Orientation.signs 5 0x32909253329092539051))).map Grid.toRows)
private def box18909_6_gram221_run0 : Option (Grid 12) := box18909_6_gram221_run0Rows.map Grid.ofRows
private theorem box18909_6_gram221_run0_eq : (box18909_6_gram219_right.bind (run row18909Orientation.signs 5 0x32909253329092539051)) = box18909_6_gram221_run0 := by decide +kernel

private theorem box18909_6_gram221_run : box18909_6_gram219_right.bind (run row18909Orientation.signs 5 0x32909253329092539051) = box18909_6_gram221_run0 :=
  box18909_6_gram221_run0_eq

private def box18909_6_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram221_run0 0 0 3 9 (-31708472236045) false).map Grid.toRows)
private def box18909_6_gram221_left : Option (Grid 12) := box18909_6_gram221_leftRows.map Grid.ofRows
private theorem box18909_6_gram221_left_eq : splitChild? row18909Orientation.signs box18909_6_gram221_run0 0 0 3 9 (-31708472236045) false = box18909_6_gram221_left := by decide +kernel

private def box18909_6_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram221_run0 0 0 3 9 (-31708472236045) true).map Grid.toRows)
private def box18909_6_gram221_right : Option (Grid 12) := box18909_6_gram221_rightRows.map Grid.ofRows
private theorem box18909_6_gram221_right_eq : splitChild? row18909Orientation.signs box18909_6_gram221_run0 0 0 3 9 (-31708472236045) true = box18909_6_gram221_right := by decide +kernel

private def box18909_6_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram221_left.bind (run row18909Orientation.signs 30 0x924121303210429621946453925365326391423163903290213042966194645392536092653263903290639565939253605243919031502132902130))).map Grid.toRows)
private def box18909_6_gram222_run0 : Option (Grid 12) := box18909_6_gram222_run0Rows.map Grid.ofRows
private theorem box18909_6_gram222_run0_eq : (box18909_6_gram221_left.bind (run row18909Orientation.signs 30 0x924121303210429621946453925365326391423163903290213042966194645392536092653263903290639565939253605243919031502132902130)) = box18909_6_gram222_run0 := by decide +kernel

private theorem box18909_6_gram222_run : box18909_6_gram221_left.bind (run row18909Orientation.signs 30 0x924121303210429621946453925365326391423163903290213042966194645392536092653263903290639565939253605243919031502132902130) = box18909_6_gram222_run0 :=
  box18909_6_gram222_run0_eq

def box18909_6_gram222 : Tree 12 := .close 30 0x924121303210429621946453925365326391423163903290213042966194645392536092653263903290639565939253605243919031502132902130
private theorem box18909_6_gram222_checked : box18909_6_gram222.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram221_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram222_run (by decide +kernel)

private def box18909_6_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram221_right.bind (run row18909Orientation.signs 28 0x4321213032104296219661946193645392536392639032906593925360929051502163903290213032102193925360524391903150212130))).map Grid.toRows)
private def box18909_6_gram223_run0 : Option (Grid 12) := box18909_6_gram223_run0Rows.map Grid.ofRows
private theorem box18909_6_gram223_run0_eq : (box18909_6_gram221_right.bind (run row18909Orientation.signs 28 0x4321213032104296219661946193645392536392639032906593925360929051502163903290213032102193925360524391903150212130)) = box18909_6_gram223_run0 := by decide +kernel

private theorem box18909_6_gram223_run : box18909_6_gram221_right.bind (run row18909Orientation.signs 28 0x4321213032104296219661946193645392536392639032906593925360929051502163903290213032102193925360524391903150212130) = box18909_6_gram223_run0 :=
  box18909_6_gram223_run0_eq

def box18909_6_gram223 : Tree 12 := .close 28 0x4321213032104296219661946193645392536392639032906593925360929051502163903290213032102193925360524391903150212130
private theorem box18909_6_gram223_checked : box18909_6_gram223.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram221_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram223_run (by decide +kernel)

def box18909_6_gram221 : Tree 12 := .split 5 0x32909253329092539051 3 9 (-31708472236045) box18909_6_gram222 box18909_6_gram223
private theorem box18909_6_gram221_checked : box18909_6_gram221.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram219_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram221_run box18909_6_gram221_left_eq box18909_6_gram221_right_eq box18909_6_gram222_checked box18909_6_gram223_checked

def box18909_6_gram219 : Tree 12 := .split 3 0x403143919031 5 9 (111333961225150) box18909_6_gram220 box18909_6_gram221
private theorem box18909_6_gram219_checked : box18909_6_gram219.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram215_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram219_run box18909_6_gram219_left_eq box18909_6_gram219_right_eq box18909_6_gram220_checked box18909_6_gram221_checked

def box18909_6_gram215 : Tree 12 := .split 18 0x917474919174749143519051423191747491917474915491435191747491549143717194 3 9 (-43352836386112) box18909_6_gram216 box18909_6_gram219
private theorem box18909_6_gram215_checked : box18909_6_gram215.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram201_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram215_run box18909_6_gram215_left_eq box18909_6_gram215_right_eq box18909_6_gram216_checked box18909_6_gram219_checked

def box18909_6_gram201 : Tree 12 := .split 1 0x9051 1 9 (110619794915045) box18909_6_gram202 box18909_6_gram215
private theorem box18909_6_gram201_checked : box18909_6_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram187_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram201_run box18909_6_gram201_left_eq box18909_6_gram201_right_eq box18909_6_gram202_checked box18909_6_gram215_checked

def box18909_6_gram187 : Tree 12 := .split 0 0x0 5 9 (93349245035687) box18909_6_gram188 box18909_6_gram201
theorem box18909_6_gram187_checked : box18909_6_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram169_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram187_run box18909_6_gram187_left_eq box18909_6_gram187_right_eq box18909_6_gram188_checked box18909_6_gram201_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
