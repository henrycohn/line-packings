module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_8_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram324_right.bind (run row12112Orientation.signs 15 0x321072832130321021303210613021303210425365826032823172302130))).map Grid.toRows)
private def box12112_8_gram418_run0 : Option (Grid 12) := box12112_8_gram418_run0Rows.map Grid.ofRows
private theorem box12112_8_gram418_run0_eq : (box12112_8_gram324_right.bind (run row12112Orientation.signs 15 0x321072832130321021303210613021303210425365826032823172302130)) = box12112_8_gram418_run0 := by decide +kernel

private theorem box12112_8_gram418_run : box12112_8_gram324_right.bind (run row12112Orientation.signs 15 0x321072832130321021303210613021303210425365826032823172302130) = box12112_8_gram418_run0 :=
  box12112_8_gram418_run0_eq

private def box12112_8_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram418_run0 0 0 3 6 (60859746385644) false).map Grid.toRows)
private def box12112_8_gram418_left : Option (Grid 12) := box12112_8_gram418_leftRows.map Grid.ofRows
private theorem box12112_8_gram418_left_eq : splitChild? row12112Orientation.signs box12112_8_gram418_run0 0 0 3 6 (60859746385644) false = box12112_8_gram418_left := by decide +kernel

private def box12112_8_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram418_run0 0 0 3 6 (60859746385644) true).map Grid.toRows)
private def box12112_8_gram418_right : Option (Grid 12) := box12112_8_gram418_rightRows.map Grid.ofRows
private theorem box12112_8_gram418_right_eq : splitChild? row12112Orientation.signs box12112_8_gram418_run0 0 0 3 6 (60859746385644) true = box12112_8_gram418_right := by decide +kernel

private def box12112_8_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram418_left.bind (run row12112Orientation.signs 6 0x917275215132516265326132))).map Grid.toRows)
private def box12112_8_gram419_run0 : Option (Grid 12) := box12112_8_gram419_run0Rows.map Grid.ofRows
private theorem box12112_8_gram419_run0_eq : (box12112_8_gram418_left.bind (run row12112Orientation.signs 6 0x917275215132516265326132)) = box12112_8_gram419_run0 := by decide +kernel

private theorem box12112_8_gram419_run : box12112_8_gram418_left.bind (run row12112Orientation.signs 6 0x917275215132516265326132) = box12112_8_gram419_run0 :=
  box12112_8_gram419_run0_eq

private def box12112_8_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram419_run0 0 0 3 6 (36761313329966) false).map Grid.toRows)
private def box12112_8_gram419_left : Option (Grid 12) := box12112_8_gram419_leftRows.map Grid.ofRows
private theorem box12112_8_gram419_left_eq : splitChild? row12112Orientation.signs box12112_8_gram419_run0 0 0 3 6 (36761313329966) false = box12112_8_gram419_left := by decide +kernel

private def box12112_8_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram419_run0 0 0 3 6 (36761313329966) true).map Grid.toRows)
private def box12112_8_gram419_right : Option (Grid 12) := box12112_8_gram419_rightRows.map Grid.ofRows
private theorem box12112_8_gram419_right_eq : splitChild? row12112Orientation.signs box12112_8_gram419_run0 0 0 3 6 (36761313329966) true = box12112_8_gram419_right := by decide +kernel

private def box12112_8_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram419_left.bind (run row12112Orientation.signs 4 0x9362927186326032))).map Grid.toRows)
private def box12112_8_gram420_run0 : Option (Grid 12) := box12112_8_gram420_run0Rows.map Grid.ofRows
private theorem box12112_8_gram420_run0_eq : (box12112_8_gram419_left.bind (run row12112Orientation.signs 4 0x9362927186326032)) = box12112_8_gram420_run0 := by decide +kernel

private theorem box12112_8_gram420_run : box12112_8_gram419_left.bind (run row12112Orientation.signs 4 0x9362927186326032) = box12112_8_gram420_run0 :=
  box12112_8_gram420_run0_eq

private def box12112_8_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram420_run0 0 0 2 8 (-132498433680413) false).map Grid.toRows)
private def box12112_8_gram420_left : Option (Grid 12) := box12112_8_gram420_leftRows.map Grid.ofRows
private theorem box12112_8_gram420_left_eq : splitChild? row12112Orientation.signs box12112_8_gram420_run0 0 0 2 8 (-132498433680413) false = box12112_8_gram420_left := by decide +kernel

private def box12112_8_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram420_run0 0 0 2 8 (-132498433680413) true).map Grid.toRows)
private def box12112_8_gram420_right : Option (Grid 12) := box12112_8_gram420_rightRows.map Grid.ofRows
private theorem box12112_8_gram420_right_eq : splitChild? row12112Orientation.signs box12112_8_gram420_run0 0 0 2 8 (-132498433680413) true = box12112_8_gram420_right := by decide +kernel

private def box12112_8_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram420_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_8_gram421_run0 : Option (Grid 12) := box12112_8_gram421_run0Rows.map Grid.ofRows
private theorem box12112_8_gram421_run0_eq : (box12112_8_gram420_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_8_gram421_run0 := by decide +kernel

private theorem box12112_8_gram421_run : box12112_8_gram420_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_8_gram421_run0 :=
  box12112_8_gram421_run0_eq

def box12112_8_gram421 : Tree 12 := .close 1 0x8032
private theorem box12112_8_gram421_checked : box12112_8_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram420_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram421_run (by decide +kernel)

private def box12112_8_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram420_right.bind (run row12112Orientation.signs 9 0x869090717032903172859183869250828132))).map Grid.toRows)
private def box12112_8_gram422_run0 : Option (Grid 12) := box12112_8_gram422_run0Rows.map Grid.ofRows
private theorem box12112_8_gram422_run0_eq : (box12112_8_gram420_right.bind (run row12112Orientation.signs 9 0x869090717032903172859183869250828132)) = box12112_8_gram422_run0 := by decide +kernel

private theorem box12112_8_gram422_run : box12112_8_gram420_right.bind (run row12112Orientation.signs 9 0x869090717032903172859183869250828132) = box12112_8_gram422_run0 :=
  box12112_8_gram422_run0_eq

private def box12112_8_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram422_run0 0 0 3 6 (24712096802127) false).map Grid.toRows)
private def box12112_8_gram422_left : Option (Grid 12) := box12112_8_gram422_leftRows.map Grid.ofRows
private theorem box12112_8_gram422_left_eq : splitChild? row12112Orientation.signs box12112_8_gram422_run0 0 0 3 6 (24712096802127) false = box12112_8_gram422_left := by decide +kernel

private def box12112_8_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram422_run0 0 0 3 6 (24712096802127) true).map Grid.toRows)
private def box12112_8_gram422_right : Option (Grid 12) := box12112_8_gram422_rightRows.map Grid.ofRows
private theorem box12112_8_gram422_right_eq : splitChild? row12112Orientation.signs box12112_8_gram422_run0 0 0 3 6 (24712096802127) true = box12112_8_gram422_right := by decide +kernel

private def box12112_8_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram422_left.bind (run row12112Orientation.signs 32 0x816484638163863261328491649143916481869064803260813061306320609880969183806360829362905292719071403186909286918380639582956293629052439190718690928691837063506395829562936292719071903186909286768391839063706393628632763265326032))).map Grid.toRows)
private def box12112_8_gram423_run0 : Option (Grid 12) := box12112_8_gram423_run0Rows.map Grid.ofRows
private theorem box12112_8_gram423_run0_eq : (box12112_8_gram422_left.bind (run row12112Orientation.signs 32 0x816484638163863261328491649143916481869064803260813061306320609880969183806360829362905292719071403186909286918380639582956293629052439190718690928691837063506395829562936292719071903186909286768391839063706393628632763265326032)) = box12112_8_gram423_run0 := by decide +kernel

private def box12112_8_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram423_run0.bind (run row12112Orientation.signs 25 0x8164846381638632613284916491439164818690648032608130613063206098809691838063608293629052927190714031))).map Grid.toRows)
private def box12112_8_gram423_run32 : Option (Grid 12) := box12112_8_gram423_run32Rows.map Grid.ofRows
private theorem box12112_8_gram423_run32_eq : (box12112_8_gram423_run0.bind (run row12112Orientation.signs 25 0x8164846381638632613284916491439164818690648032608130613063206098809691838063608293629052927190714031)) = box12112_8_gram423_run32 := by decide +kernel

private theorem box12112_8_gram423_run : box12112_8_gram422_left.bind (run row12112Orientation.signs 57 0x816484638163863261328491649143916481869064803260813061306320609880969183806360829362905292719071403186909286918380639582956293629052439190718690928691837063506395829562936292719071903186909286768391839063706393628632763265326032) = box12112_8_gram423_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x816484638163863261328491649143916481869064803260813061306320609880969183806360829362905292719071403186909286918380639582956293629052439190718690928691837063506395829562936292719071903186909286768391839063706393628632763265326032 box12112_8_gram423_run0_eq (box12112_8_gram423_run32_eq)

def box12112_8_gram423 : Tree 12 := .close 57 0x816484638163863261328491649143916481869064803260813061306320609880969183806360829362905292719071403186909286918380639582956293629052439190718690928691837063506395829562936292719071903186909286768391839063706393628632763265326032
private theorem box12112_8_gram423_checked : box12112_8_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram422_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram423_run (by decide +kernel)

private def box12112_8_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram422_right.bind (run row12112Orientation.signs 6 0x403143919071706393627683))).map Grid.toRows)
private def box12112_8_gram424_run0 : Option (Grid 12) := box12112_8_gram424_run0Rows.map Grid.ofRows
private theorem box12112_8_gram424_run0_eq : (box12112_8_gram422_right.bind (run row12112Orientation.signs 6 0x403143919071706393627683)) = box12112_8_gram424_run0 := by decide +kernel

private theorem box12112_8_gram424_run : box12112_8_gram422_right.bind (run row12112Orientation.signs 6 0x403143919071706393627683) = box12112_8_gram424_run0 :=
  box12112_8_gram424_run0_eq

private def box12112_8_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram424_run0 0 0 2 3 (88581309027744) false).map Grid.toRows)
private def box12112_8_gram424_left : Option (Grid 12) := box12112_8_gram424_leftRows.map Grid.ofRows
private theorem box12112_8_gram424_left_eq : splitChild? row12112Orientation.signs box12112_8_gram424_run0 0 0 2 3 (88581309027744) false = box12112_8_gram424_left := by decide +kernel

private def box12112_8_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram424_run0 0 0 2 3 (88581309027744) true).map Grid.toRows)
private def box12112_8_gram424_right : Option (Grid 12) := box12112_8_gram424_rightRows.map Grid.ofRows
private theorem box12112_8_gram424_right_eq : splitChild? row12112Orientation.signs box12112_8_gram424_run0 0 0 2 3 (88581309027744) true = box12112_8_gram424_right := by decide +kernel

private def box12112_8_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram424_left.bind (run row12112Orientation.signs 18 0x916464916481643091838163849143918690918393629062815281326132513260322130))).map Grid.toRows)
private def box12112_8_gram425_run0 : Option (Grid 12) := box12112_8_gram425_run0Rows.map Grid.ofRows
private theorem box12112_8_gram425_run0_eq : (box12112_8_gram424_left.bind (run row12112Orientation.signs 18 0x916464916481643091838163849143918690918393629062815281326132513260322130)) = box12112_8_gram425_run0 := by decide +kernel

private theorem box12112_8_gram425_run : box12112_8_gram424_left.bind (run row12112Orientation.signs 18 0x916464916481643091838163849143918690918393629062815281326132513260322130) = box12112_8_gram425_run0 :=
  box12112_8_gram425_run0_eq

def box12112_8_gram425 : Tree 12 := .close 18 0x916464916481643091838163849143918690918393629062815281326132513260322130
private theorem box12112_8_gram425_checked : box12112_8_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram424_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram425_run (by decide +kernel)

private def box12112_8_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram424_right.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_8_gram426_run0 : Option (Grid 12) := box12112_8_gram426_run0Rows.map Grid.ofRows
private theorem box12112_8_gram426_run0_eq : (box12112_8_gram424_right.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_8_gram426_run0 := by decide +kernel

private theorem box12112_8_gram426_run : box12112_8_gram424_right.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_8_gram426_run0 :=
  box12112_8_gram426_run0_eq

def box12112_8_gram426 : Tree 12 := .close 3 0x829692868632
private theorem box12112_8_gram426_checked : box12112_8_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram424_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram426_run (by decide +kernel)

def box12112_8_gram424 : Tree 12 := .split 6 0x403143919071706393627683 2 3 (88581309027744) box12112_8_gram425 box12112_8_gram426
private theorem box12112_8_gram424_checked : box12112_8_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram422_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram424_run box12112_8_gram424_left_eq box12112_8_gram424_right_eq box12112_8_gram425_checked box12112_8_gram426_checked

def box12112_8_gram422 : Tree 12 := .split 9 0x869090717032903172859183869250828132 3 6 (24712096802127) box12112_8_gram423 box12112_8_gram424
private theorem box12112_8_gram422_checked : box12112_8_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram420_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram422_run box12112_8_gram422_left_eq box12112_8_gram422_right_eq box12112_8_gram423_checked box12112_8_gram424_checked

def box12112_8_gram420 : Tree 12 := .split 4 0x9362927186326032 2 8 (-132498433680413) box12112_8_gram421 box12112_8_gram422
private theorem box12112_8_gram420_checked : box12112_8_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram419_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram420_run box12112_8_gram420_left_eq box12112_8_gram420_right_eq box12112_8_gram421_checked box12112_8_gram422_checked

private def box12112_8_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram419_right.bind (run row12112Orientation.signs 2 0x8653b162))).map Grid.toRows)
private def box12112_8_gram427_run0 : Option (Grid 12) := box12112_8_gram427_run0Rows.map Grid.ofRows
private theorem box12112_8_gram427_run0_eq : (box12112_8_gram419_right.bind (run row12112Orientation.signs 2 0x8653b162)) = box12112_8_gram427_run0 := by decide +kernel

private theorem box12112_8_gram427_run : box12112_8_gram419_right.bind (run row12112Orientation.signs 2 0x8653b162) = box12112_8_gram427_run0 :=
  box12112_8_gram427_run0_eq

private def box12112_8_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram427_run0 0 0 2 8 (-132498433680413) false).map Grid.toRows)
private def box12112_8_gram427_left : Option (Grid 12) := box12112_8_gram427_leftRows.map Grid.ofRows
private theorem box12112_8_gram427_left_eq : splitChild? row12112Orientation.signs box12112_8_gram427_run0 0 0 2 8 (-132498433680413) false = box12112_8_gram427_left := by decide +kernel

private def box12112_8_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram427_run0 0 0 2 8 (-132498433680413) true).map Grid.toRows)
private def box12112_8_gram427_right : Option (Grid 12) := box12112_8_gram427_rightRows.map Grid.ofRows
private theorem box12112_8_gram427_right_eq : splitChild? row12112Orientation.signs box12112_8_gram427_run0 0 0 2 8 (-132498433680413) true = box12112_8_gram427_right := by decide +kernel

private def box12112_8_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram427_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_8_gram428_run0 : Option (Grid 12) := box12112_8_gram428_run0Rows.map Grid.ofRows
private theorem box12112_8_gram428_run0_eq : (box12112_8_gram427_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_8_gram428_run0 := by decide +kernel

private theorem box12112_8_gram428_run : box12112_8_gram427_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_8_gram428_run0 :=
  box12112_8_gram428_run0_eq

def box12112_8_gram428 : Tree 12 := .close 1 0x8032
private theorem box12112_8_gram428_checked : box12112_8_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram427_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram428_run (by decide +kernel)

private def box12112_8_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram427_right.bind (run row12112Orientation.signs 3 0x927172858132))).map Grid.toRows)
private def box12112_8_gram429_run0 : Option (Grid 12) := box12112_8_gram429_run0Rows.map Grid.ofRows
private theorem box12112_8_gram429_run0_eq : (box12112_8_gram427_right.bind (run row12112Orientation.signs 3 0x927172858132)) = box12112_8_gram429_run0 := by decide +kernel

private theorem box12112_8_gram429_run : box12112_8_gram427_right.bind (run row12112Orientation.signs 3 0x927172858132) = box12112_8_gram429_run0 :=
  box12112_8_gram429_run0_eq

private def box12112_8_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram429_run0 0 0 3 6 (48810529857805) false).map Grid.toRows)
private def box12112_8_gram429_left : Option (Grid 12) := box12112_8_gram429_leftRows.map Grid.ofRows
private theorem box12112_8_gram429_left_eq : splitChild? row12112Orientation.signs box12112_8_gram429_run0 0 0 3 6 (48810529857805) false = box12112_8_gram429_left := by decide +kernel

private def box12112_8_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram429_run0 0 0 3 6 (48810529857805) true).map Grid.toRows)
private def box12112_8_gram429_right : Option (Grid 12) := box12112_8_gram429_rightRows.map Grid.ofRows
private theorem box12112_8_gram429_right_eq : splitChild? row12112Orientation.signs box12112_8_gram429_run0 0 0 3 6 (48810529857805) true = box12112_8_gram429_right := by decide +kernel

private def box12112_8_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram429_left.bind (run row12112Orientation.signs 10 0x4031869043919071918370639362906276326032))).map Grid.toRows)
private def box12112_8_gram430_run0 : Option (Grid 12) := box12112_8_gram430_run0Rows.map Grid.ofRows
private theorem box12112_8_gram430_run0_eq : (box12112_8_gram429_left.bind (run row12112Orientation.signs 10 0x4031869043919071918370639362906276326032)) = box12112_8_gram430_run0 := by decide +kernel

private theorem box12112_8_gram430_run : box12112_8_gram429_left.bind (run row12112Orientation.signs 10 0x4031869043919071918370639362906276326032) = box12112_8_gram430_run0 :=
  box12112_8_gram430_run0_eq

private def box12112_8_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram430_run0 0 0 2 3 (88581309027744) false).map Grid.toRows)
private def box12112_8_gram430_left : Option (Grid 12) := box12112_8_gram430_leftRows.map Grid.ofRows
private theorem box12112_8_gram430_left_eq : splitChild? row12112Orientation.signs box12112_8_gram430_run0 0 0 2 3 (88581309027744) false = box12112_8_gram430_left := by decide +kernel

private def box12112_8_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram430_run0 0 0 2 3 (88581309027744) true).map Grid.toRows)
private def box12112_8_gram430_right : Option (Grid 12) := box12112_8_gram430_rightRows.map Grid.ofRows
private theorem box12112_8_gram430_right_eq : splitChild? row12112Orientation.signs box12112_8_gram430_run0 0 0 2 3 (88581309027744) true = box12112_8_gram430_right := by decide +kernel

private def box12112_8_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram430_left.bind (run row12112Orientation.signs 9 0x619464304391918393626132603292712130))).map Grid.toRows)
private def box12112_8_gram431_run0 : Option (Grid 12) := box12112_8_gram431_run0Rows.map Grid.ofRows
private theorem box12112_8_gram431_run0_eq : (box12112_8_gram430_left.bind (run row12112Orientation.signs 9 0x619464304391918393626132603292712130)) = box12112_8_gram431_run0 := by decide +kernel

private theorem box12112_8_gram431_run : box12112_8_gram430_left.bind (run row12112Orientation.signs 9 0x619464304391918393626132603292712130) = box12112_8_gram431_run0 :=
  box12112_8_gram431_run0_eq

def box12112_8_gram431 : Tree 12 := .close 9 0x619464304391918393626132603292712130
private theorem box12112_8_gram431_checked : box12112_8_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram430_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram431_run (by decide +kernel)

private def box12112_8_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram430_right.bind (run row12112Orientation.signs 7 0x6198819691838632813261322130))).map Grid.toRows)
private def box12112_8_gram432_run0 : Option (Grid 12) := box12112_8_gram432_run0Rows.map Grid.ofRows
private theorem box12112_8_gram432_run0_eq : (box12112_8_gram430_right.bind (run row12112Orientation.signs 7 0x6198819691838632813261322130)) = box12112_8_gram432_run0 := by decide +kernel

private theorem box12112_8_gram432_run : box12112_8_gram430_right.bind (run row12112Orientation.signs 7 0x6198819691838632813261322130) = box12112_8_gram432_run0 :=
  box12112_8_gram432_run0_eq

def box12112_8_gram432 : Tree 12 := .close 7 0x6198819691838632813261322130
private theorem box12112_8_gram432_checked : box12112_8_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram430_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram432_run (by decide +kernel)

def box12112_8_gram430 : Tree 12 := .split 10 0x4031869043919071918370639362906276326032 2 3 (88581309027744) box12112_8_gram431 box12112_8_gram432
private theorem box12112_8_gram430_checked : box12112_8_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram429_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram430_run box12112_8_gram430_left_eq box12112_8_gram430_right_eq box12112_8_gram431_checked box12112_8_gram432_checked

private def box12112_8_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram429_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3724031439190719183b26370639362906276326032))).map Grid.toRows)
private def box12112_8_gram433_run0 : Option (Grid 12) := box12112_8_gram433_run0Rows.map Grid.ofRows
private theorem box12112_8_gram433_run0_eq : (box12112_8_gram429_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3724031439190719183b26370639362906276326032)) = box12112_8_gram433_run0 := by decide +kernel

private theorem box12112_8_gram433_run : box12112_8_gram429_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3724031439190719183b26370639362906276326032) = box12112_8_gram433_run0 :=
  box12112_8_gram433_run0_eq

private def box12112_8_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram433_run0 0 0 2 3 (88581309027744) false).map Grid.toRows)
private def box12112_8_gram433_left : Option (Grid 12) := box12112_8_gram433_leftRows.map Grid.ofRows
private theorem box12112_8_gram433_left_eq : splitChild? row12112Orientation.signs box12112_8_gram433_run0 0 0 2 3 (88581309027744) false = box12112_8_gram433_left := by decide +kernel

private def box12112_8_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram433_run0 0 0 2 3 (88581309027744) true).map Grid.toRows)
private def box12112_8_gram433_right : Option (Grid 12) := box12112_8_gram433_rightRows.map Grid.ofRows
private theorem box12112_8_gram433_right_eq : splitChild? row12112Orientation.signs box12112_8_gram433_run0 0 0 2 3 (88581309027744) true = box12112_8_gram433_right := by decide +kernel

private def box12112_8_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram433_left.bind (run row12112Orientation.signs 26 0xb241b42142a5b263b372b172b432a2b1439154614210b1a5a19472839183b563b263b372b1729362815265328132613251322130))).map Grid.toRows)
private def box12112_8_gram434_run0 : Option (Grid 12) := box12112_8_gram434_run0Rows.map Grid.ofRows
private theorem box12112_8_gram434_run0_eq : (box12112_8_gram433_left.bind (run row12112Orientation.signs 26 0xb241b42142a5b263b372b172b432a2b1439154614210b1a5a19472839183b563b263b372b1729362815265328132613251322130)) = box12112_8_gram434_run0 := by decide +kernel

private theorem box12112_8_gram434_run : box12112_8_gram433_left.bind (run row12112Orientation.signs 26 0xb241b42142a5b263b372b172b432a2b1439154614210b1a5a19472839183b563b263b372b1729362815265328132613251322130) = box12112_8_gram434_run0 :=
  box12112_8_gram434_run0_eq

def box12112_8_gram434 : Tree 12 := .close 26 0xb241b42142a5b263b372b172b432a2b1439154614210b1a5a19472839183b563b263b372b1729362815265328132613251322130
private theorem box12112_8_gram434_checked : box12112_8_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram433_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram434_run (by decide +kernel)

private def box12112_8_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram433_right.bind (run row12112Orientation.signs 15 0x809690628632603290717031869032109183718393629062813260322130))).map Grid.toRows)
private def box12112_8_gram435_run0 : Option (Grid 12) := box12112_8_gram435_run0Rows.map Grid.ofRows
private theorem box12112_8_gram435_run0_eq : (box12112_8_gram433_right.bind (run row12112Orientation.signs 15 0x809690628632603290717031869032109183718393629062813260322130)) = box12112_8_gram435_run0 := by decide +kernel

private theorem box12112_8_gram435_run : box12112_8_gram433_right.bind (run row12112Orientation.signs 15 0x809690628632603290717031869032109183718393629062813260322130) = box12112_8_gram435_run0 :=
  box12112_8_gram435_run0_eq

def box12112_8_gram435 : Tree 12 := .close 15 0x809690628632603290717031869032109183718393629062813260322130
private theorem box12112_8_gram435_checked : box12112_8_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram433_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram435_run (by decide +kernel)

def box12112_8_gram433 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b3724031439190719183b26370639362906276326032 2 3 (88581309027744) box12112_8_gram434 box12112_8_gram435
private theorem box12112_8_gram433_checked : box12112_8_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram429_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram433_run box12112_8_gram433_left_eq box12112_8_gram433_right_eq box12112_8_gram434_checked box12112_8_gram435_checked

def box12112_8_gram429 : Tree 12 := .split 3 0x927172858132 3 6 (48810529857805) box12112_8_gram430 box12112_8_gram433
private theorem box12112_8_gram429_checked : box12112_8_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram427_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram429_run box12112_8_gram429_left_eq box12112_8_gram429_right_eq box12112_8_gram430_checked box12112_8_gram433_checked

def box12112_8_gram427 : Tree 12 := .split 2 0x8653b162 2 8 (-132498433680413) box12112_8_gram428 box12112_8_gram429
private theorem box12112_8_gram427_checked : box12112_8_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram419_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram427_run box12112_8_gram427_left_eq box12112_8_gram427_right_eq box12112_8_gram428_checked box12112_8_gram429_checked

def box12112_8_gram419 : Tree 12 := .split 6 0x917275215132516265326132 3 6 (36761313329966) box12112_8_gram420 box12112_8_gram427
private theorem box12112_8_gram419_checked : box12112_8_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram418_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram419_run box12112_8_gram419_left_eq box12112_8_gram419_right_eq box12112_8_gram420_checked box12112_8_gram427_checked

private def box12112_8_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram418_right.bind (run row12112Orientation.signs 7 0x9271917275215132516265326132))).map Grid.toRows)
private def box12112_8_gram436_run0 : Option (Grid 12) := box12112_8_gram436_run0Rows.map Grid.ofRows
private theorem box12112_8_gram436_run0_eq : (box12112_8_gram418_right.bind (run row12112Orientation.signs 7 0x9271917275215132516265326132)) = box12112_8_gram436_run0 := by decide +kernel

private theorem box12112_8_gram436_run : box12112_8_gram418_right.bind (run row12112Orientation.signs 7 0x9271917275215132516265326132) = box12112_8_gram436_run0 :=
  box12112_8_gram436_run0_eq

private def box12112_8_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram436_run0 0 0 3 6 (84958179441322) false).map Grid.toRows)
private def box12112_8_gram436_left : Option (Grid 12) := box12112_8_gram436_leftRows.map Grid.ofRows
private theorem box12112_8_gram436_left_eq : splitChild? row12112Orientation.signs box12112_8_gram436_run0 0 0 3 6 (84958179441322) false = box12112_8_gram436_left := by decide +kernel

private def box12112_8_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram436_run0 0 0 3 6 (84958179441322) true).map Grid.toRows)
private def box12112_8_gram436_right : Option (Grid 12) := box12112_8_gram436_rightRows.map Grid.ofRows
private theorem box12112_8_gram436_right_eq : splitChild? row12112Orientation.signs box12112_8_gram436_run0 0 0 3 6 (84958179441322) true = box12112_8_gram436_right := by decide +kernel

private def box12112_8_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram436_left.bind (run row12112Orientation.signs 2 0xb1626132))).map Grid.toRows)
private def box12112_8_gram437_run0 : Option (Grid 12) := box12112_8_gram437_run0Rows.map Grid.ofRows
private theorem box12112_8_gram437_run0_eq : (box12112_8_gram436_left.bind (run row12112Orientation.signs 2 0xb1626132)) = box12112_8_gram437_run0 := by decide +kernel

private theorem box12112_8_gram437_run : box12112_8_gram436_left.bind (run row12112Orientation.signs 2 0xb1626132) = box12112_8_gram437_run0 :=
  box12112_8_gram437_run0_eq

private def box12112_8_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram437_run0 0 0 2 8 (-132498433680413) false).map Grid.toRows)
private def box12112_8_gram437_left : Option (Grid 12) := box12112_8_gram437_leftRows.map Grid.ofRows
private theorem box12112_8_gram437_left_eq : splitChild? row12112Orientation.signs box12112_8_gram437_run0 0 0 2 8 (-132498433680413) false = box12112_8_gram437_left := by decide +kernel

private def box12112_8_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram437_run0 0 0 2 8 (-132498433680413) true).map Grid.toRows)
private def box12112_8_gram437_right : Option (Grid 12) := box12112_8_gram437_rightRows.map Grid.ofRows
private theorem box12112_8_gram437_right_eq : splitChild? row12112Orientation.signs box12112_8_gram437_run0 0 0 2 8 (-132498433680413) true = box12112_8_gram437_right := by decide +kernel

private def box12112_8_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram437_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_8_gram438_run0 : Option (Grid 12) := box12112_8_gram438_run0Rows.map Grid.ofRows
private theorem box12112_8_gram438_run0_eq : (box12112_8_gram437_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_8_gram438_run0 := by decide +kernel

private theorem box12112_8_gram438_run : box12112_8_gram437_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_8_gram438_run0 :=
  box12112_8_gram438_run0_eq

def box12112_8_gram438 : Tree 12 := .close 1 0x8032
private theorem box12112_8_gram438_checked : box12112_8_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram437_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram438_run (by decide +kernel)

private def box12112_8_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram437_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_8_gram439_run0 : Option (Grid 12) := box12112_8_gram439_run0Rows.map Grid.ofRows
private theorem box12112_8_gram439_run0_eq : (box12112_8_gram437_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_8_gram439_run0 := by decide +kernel

private theorem box12112_8_gram439_run : box12112_8_gram437_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_8_gram439_run0 :=
  box12112_8_gram439_run0_eq

private def box12112_8_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram439_run0 0 0 3 6 (72908962913483) false).map Grid.toRows)
private def box12112_8_gram439_left : Option (Grid 12) := box12112_8_gram439_leftRows.map Grid.ofRows
private theorem box12112_8_gram439_left_eq : splitChild? row12112Orientation.signs box12112_8_gram439_run0 0 0 3 6 (72908962913483) false = box12112_8_gram439_left := by decide +kernel

private def box12112_8_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram439_run0 0 0 3 6 (72908962913483) true).map Grid.toRows)
private def box12112_8_gram439_right : Option (Grid 12) := box12112_8_gram439_rightRows.map Grid.ofRows
private theorem box12112_8_gram439_right_eq : splitChild? row12112Orientation.signs box12112_8_gram439_run0 0 0 3 6 (72908962913483) true = box12112_8_gram439_right := by decide +kernel

private def box12112_8_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram439_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b3724031b263439193629162))).map Grid.toRows)
private def box12112_8_gram440_run0 : Option (Grid 12) := box12112_8_gram440_run0Rows.map Grid.ofRows
private theorem box12112_8_gram440_run0_eq : (box12112_8_gram439_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b3724031b263439193629162)) = box12112_8_gram440_run0 := by decide +kernel

private theorem box12112_8_gram440_run : box12112_8_gram439_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b3724031b263439193629162) = box12112_8_gram440_run0 :=
  box12112_8_gram440_run0_eq

private def box12112_8_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram440_run0 0 0 2 3 (88581309027744) false).map Grid.toRows)
private def box12112_8_gram440_left : Option (Grid 12) := box12112_8_gram440_leftRows.map Grid.ofRows
private theorem box12112_8_gram440_left_eq : splitChild? row12112Orientation.signs box12112_8_gram440_run0 0 0 2 3 (88581309027744) false = box12112_8_gram440_left := by decide +kernel

private def box12112_8_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram440_run0 0 0 2 3 (88581309027744) true).map Grid.toRows)
private def box12112_8_gram440_right : Option (Grid 12) := box12112_8_gram440_rightRows.map Grid.ofRows
private theorem box12112_8_gram440_right_eq : splitChild? row12112Orientation.signs box12112_8_gram440_run0 0 0 2 3 (88581309027744) true = box12112_8_gram440_right := by decide +kernel

private def box12112_8_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram440_left.bind (run row12112Orientation.signs 32 0xb1a4a194a1b2a982b172a152b432a2b143919271a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532813261325132927175212130))).map Grid.toRows)
private def box12112_8_gram441_run0 : Option (Grid 12) := box12112_8_gram441_run0Rows.map Grid.ofRows
private theorem box12112_8_gram441_run0_eq : (box12112_8_gram440_left.bind (run row12112Orientation.signs 32 0xb1a4a194a1b2a982b172a152b432a2b143919271a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532813261325132927175212130)) = box12112_8_gram441_run0 := by decide +kernel

private theorem box12112_8_gram441_run : box12112_8_gram440_left.bind (run row12112Orientation.signs 32 0xb1a4a194a1b2a982b172a152b432a2b143919271a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532813261325132927175212130) = box12112_8_gram441_run0 :=
  box12112_8_gram441_run0_eq

def box12112_8_gram441 : Tree 12 := .close 32 0xb1a4a194a1b2a982b172a152b432a2b143919271a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532813261325132927175212130
private theorem box12112_8_gram441_checked : box12112_8_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram440_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram441_run (by decide +kernel)

private def box12112_8_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram440_right.bind (run row12112Orientation.signs 14 0x61946132643021303210603243912130321091839362813292712130))).map Grid.toRows)
private def box12112_8_gram442_run0 : Option (Grid 12) := box12112_8_gram442_run0Rows.map Grid.ofRows
private theorem box12112_8_gram442_run0_eq : (box12112_8_gram440_right.bind (run row12112Orientation.signs 14 0x61946132643021303210603243912130321091839362813292712130)) = box12112_8_gram442_run0 := by decide +kernel

private theorem box12112_8_gram442_run : box12112_8_gram440_right.bind (run row12112Orientation.signs 14 0x61946132643021303210603243912130321091839362813292712130) = box12112_8_gram442_run0 :=
  box12112_8_gram442_run0_eq

def box12112_8_gram442 : Tree 12 := .close 14 0x61946132643021303210603243912130321091839362813292712130
private theorem box12112_8_gram442_checked : box12112_8_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram440_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram442_run (by decide +kernel)

def box12112_8_gram440 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b3724031b263439193629162 2 3 (88581309027744) box12112_8_gram441 box12112_8_gram442
private theorem box12112_8_gram440_checked : box12112_8_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram439_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram440_run box12112_8_gram440_left_eq box12112_8_gram440_right_eq box12112_8_gram441_checked box12112_8_gram442_checked

private def box12112_8_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram439_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3724031b263b37243917683b263936291626132))).map Grid.toRows)
private def box12112_8_gram443_run0 : Option (Grid 12) := box12112_8_gram443_run0Rows.map Grid.ofRows
private theorem box12112_8_gram443_run0_eq : (box12112_8_gram439_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3724031b263b37243917683b263936291626132)) = box12112_8_gram443_run0 := by decide +kernel

private theorem box12112_8_gram443_run : box12112_8_gram439_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3724031b263b37243917683b263936291626132) = box12112_8_gram443_run0 :=
  box12112_8_gram443_run0_eq

private def box12112_8_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram443_run0 0 0 2 3 (88581309027744) false).map Grid.toRows)
private def box12112_8_gram443_left : Option (Grid 12) := box12112_8_gram443_leftRows.map Grid.ofRows
private theorem box12112_8_gram443_left_eq : splitChild? row12112Orientation.signs box12112_8_gram443_run0 0 0 2 3 (88581309027744) false = box12112_8_gram443_left := by decide +kernel

private def box12112_8_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram443_run0 0 0 2 3 (88581309027744) true).map Grid.toRows)
private def box12112_8_gram443_right : Option (Grid 12) := box12112_8_gram443_rightRows.map Grid.ofRows
private theorem box12112_8_gram443_right_eq : splitChild? row12112Orientation.signs box12112_8_gram443_run0 0 0 2 3 (88581309027744) true = box12112_8_gram443_right := by decide +kernel

private def box12112_8_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram443_left.bind (run row12112Orientation.signs 17 0xa1b2b1a2b172a152a2b1a25151bab1a5a194b563b263b372b1729162653251322130))).map Grid.toRows)
private def box12112_8_gram444_run0 : Option (Grid 12) := box12112_8_gram444_run0Rows.map Grid.ofRows
private theorem box12112_8_gram444_run0_eq : (box12112_8_gram443_left.bind (run row12112Orientation.signs 17 0xa1b2b1a2b172a152a2b1a25151bab1a5a194b563b263b372b1729162653251322130)) = box12112_8_gram444_run0 := by decide +kernel

private theorem box12112_8_gram444_run : box12112_8_gram443_left.bind (run row12112Orientation.signs 17 0xa1b2b1a2b172a152a2b1a25151bab1a5a194b563b263b372b1729162653251322130) = box12112_8_gram444_run0 :=
  box12112_8_gram444_run0_eq

def box12112_8_gram444 : Tree 12 := .close 17 0xa1b2b1a2b172a152a2b1a25151bab1a5a194b563b263b372b1729162653251322130
private theorem box12112_8_gram444_checked : box12112_8_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram443_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram444_run (by decide +kernel)

private def box12112_8_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram443_right.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b342432164304230213042103210409672857283b263b37290626432603290714031752143212130421032107183b26370634253b3729162813260322130))).map Grid.toRows)
private def box12112_8_gram445_run0 : Option (Grid 12) := box12112_8_gram445_run0Rows.map Grid.ofRows
private theorem box12112_8_gram445_run0_eq : (box12112_8_gram443_right.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b342432164304230213042103210409672857283b263b37290626432603290714031752143212130421032107183b26370634253b3729162813260322130)) = box12112_8_gram445_run0 := by decide +kernel

private def box12112_8_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram445_run0.bind (run row12112Orientation.signs 3 0x42b3b2634263))).map Grid.toRows)
private def box12112_8_gram445_run32 : Option (Grid 12) := box12112_8_gram445_run32Rows.map Grid.ofRows
private theorem box12112_8_gram445_run32_eq : (box12112_8_gram445_run0.bind (run row12112Orientation.signs 3 0x42b3b2634263)) = box12112_8_gram445_run32 := by decide +kernel

private theorem box12112_8_gram445_run : box12112_8_gram443_right.bind (run row12112Orientation.signs 35 0x42b3b2634263b372b342432164304230213042103210409672857283b263b37290626432603290714031752143212130421032107183b26370634253b3729162813260322130) = box12112_8_gram445_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x42b3b2634263b372b342432164304230213042103210409672857283b263b37290626432603290714031752143212130421032107183b26370634253b3729162813260322130 box12112_8_gram445_run0_eq (box12112_8_gram445_run32_eq)

def box12112_8_gram445 : Tree 12 := .close 35 0x42b3b2634263b372b342432164304230213042103210409672857283b263b37290626432603290714031752143212130421032107183b26370634253b3729162813260322130
private theorem box12112_8_gram445_checked : box12112_8_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram443_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram445_run (by decide +kernel)

def box12112_8_gram443 : Tree 12 := .split 15 0xb263b372b263b372b263b3724031b263b37243917683b263936291626132 2 3 (88581309027744) box12112_8_gram444 box12112_8_gram445
private theorem box12112_8_gram443_checked : box12112_8_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram439_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram443_run box12112_8_gram443_left_eq box12112_8_gram443_right_eq box12112_8_gram444_checked box12112_8_gram445_checked

def box12112_8_gram439 : Tree 12 := .split 1 0x7285 3 6 (72908962913483) box12112_8_gram440 box12112_8_gram443
private theorem box12112_8_gram439_checked : box12112_8_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram437_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram439_run box12112_8_gram439_left_eq box12112_8_gram439_right_eq box12112_8_gram440_checked box12112_8_gram443_checked

def box12112_8_gram437 : Tree 12 := .split 2 0xb1626132 2 8 (-132498433680413) box12112_8_gram438 box12112_8_gram439
private theorem box12112_8_gram437_checked : box12112_8_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram436_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram437_run box12112_8_gram437_left_eq box12112_8_gram437_right_eq box12112_8_gram438_checked box12112_8_gram439_checked

private def box12112_8_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram436_right.bind (run row12112Orientation.signs 5 0xb120a194b06391626132))).map Grid.toRows)
private def box12112_8_gram446_run0 : Option (Grid 12) := box12112_8_gram446_run0Rows.map Grid.ofRows
private theorem box12112_8_gram446_run0_eq : (box12112_8_gram436_right.bind (run row12112Orientation.signs 5 0xb120a194b06391626132)) = box12112_8_gram446_run0 := by decide +kernel

private theorem box12112_8_gram446_run : box12112_8_gram436_right.bind (run row12112Orientation.signs 5 0xb120a194b06391626132) = box12112_8_gram446_run0 :=
  box12112_8_gram446_run0_eq

private def box12112_8_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram446_run0 0 0 2 8 (-132498433680413) false).map Grid.toRows)
private def box12112_8_gram446_left : Option (Grid 12) := box12112_8_gram446_leftRows.map Grid.ofRows
private theorem box12112_8_gram446_left_eq : splitChild? row12112Orientation.signs box12112_8_gram446_run0 0 0 2 8 (-132498433680413) false = box12112_8_gram446_left := by decide +kernel

private def box12112_8_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram446_run0 0 0 2 8 (-132498433680413) true).map Grid.toRows)
private def box12112_8_gram446_right : Option (Grid 12) := box12112_8_gram446_rightRows.map Grid.ofRows
private theorem box12112_8_gram446_right_eq : splitChild? row12112Orientation.signs box12112_8_gram446_run0 0 0 2 8 (-132498433680413) true = box12112_8_gram446_right := by decide +kernel

private def box12112_8_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram446_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_8_gram447_run0 : Option (Grid 12) := box12112_8_gram447_run0Rows.map Grid.ofRows
private theorem box12112_8_gram447_run0_eq : (box12112_8_gram446_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_8_gram447_run0 := by decide +kernel

private theorem box12112_8_gram447_run : box12112_8_gram446_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_8_gram447_run0 :=
  box12112_8_gram447_run0_eq

def box12112_8_gram447 : Tree 12 := .close 1 0x8032
private theorem box12112_8_gram447_checked : box12112_8_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram446_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram447_run (by decide +kernel)

private def box12112_8_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram446_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_8_gram448_run0 : Option (Grid 12) := box12112_8_gram448_run0Rows.map Grid.ofRows
private theorem box12112_8_gram448_run0_eq : (box12112_8_gram446_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_8_gram448_run0 := by decide +kernel

private theorem box12112_8_gram448_run : box12112_8_gram446_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_8_gram448_run0 :=
  box12112_8_gram448_run0_eq

private def box12112_8_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram448_run0 0 0 3 6 (97007395969161) false).map Grid.toRows)
private def box12112_8_gram448_left : Option (Grid 12) := box12112_8_gram448_leftRows.map Grid.ofRows
private theorem box12112_8_gram448_left_eq : splitChild? row12112Orientation.signs box12112_8_gram448_run0 0 0 3 6 (97007395969161) false = box12112_8_gram448_left := by decide +kernel

private def box12112_8_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram448_run0 0 0 3 6 (97007395969161) true).map Grid.toRows)
private def box12112_8_gram448_right : Option (Grid 12) := box12112_8_gram448_rightRows.map Grid.ofRows
private theorem box12112_8_gram448_right_eq : splitChild? row12112Orientation.signs box12112_8_gram448_run0 0 0 3 6 (97007395969161) true = box12112_8_gram448_right := by decide +kernel

private def box12112_8_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram448_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b362b263b372b263b3724031b263b3724391b263936291626132))).map Grid.toRows)
private def box12112_8_gram449_run0 : Option (Grid 12) := box12112_8_gram449_run0Rows.map Grid.ofRows
private theorem box12112_8_gram449_run0_eq : (box12112_8_gram448_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b362b263b372b263b3724031b263b3724391b263936291626132)) = box12112_8_gram449_run0 := by decide +kernel

private theorem box12112_8_gram449_run : box12112_8_gram448_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b362b263b372b263b3724031b263b3724391b263936291626132) = box12112_8_gram449_run0 :=
  box12112_8_gram449_run0_eq

private def box12112_8_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram449_run0 0 0 2 3 (88581309027744) false).map Grid.toRows)
private def box12112_8_gram449_left : Option (Grid 12) := box12112_8_gram449_leftRows.map Grid.ofRows
private theorem box12112_8_gram449_left_eq : splitChild? row12112Orientation.signs box12112_8_gram449_run0 0 0 2 3 (88581309027744) false = box12112_8_gram449_left := by decide +kernel

private def box12112_8_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram449_run0 0 0 2 3 (88581309027744) true).map Grid.toRows)
private def box12112_8_gram449_right : Option (Grid 12) := box12112_8_gram449_rightRows.map Grid.ofRows
private theorem box12112_8_gram449_right_eq : splitChild? row12112Orientation.signs box12112_8_gram449_run0 0 0 2 3 (88581309027744) true = box12112_8_gram449_right := by decide +kernel

private def box12112_8_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram449_left.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362653251322130))).map Grid.toRows)
private def box12112_8_gram450_run0 : Option (Grid 12) := box12112_8_gram450_run0Rows.map Grid.ofRows
private theorem box12112_8_gram450_run0_eq : (box12112_8_gram449_left.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362653251322130)) = box12112_8_gram450_run0 := by decide +kernel

private theorem box12112_8_gram450_run : box12112_8_gram449_left.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362653251322130) = box12112_8_gram450_run0 :=
  box12112_8_gram450_run0_eq

def box12112_8_gram450 : Tree 12 := .close 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362653251322130
private theorem box12112_8_gram450_checked : box12112_8_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram449_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram450_run (by decide +kernel)

private def box12112_8_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram449_right.bind (run row12112Orientation.signs 32 0x2164615442b3b2634263b3726532613251325461645143512130321054ba72857283b563b263b372b3626532b4326132513254617521432121304210321072857283b2634253b37265326132513275212130))).map Grid.toRows)
private def box12112_8_gram451_run0 : Option (Grid 12) := box12112_8_gram451_run0Rows.map Grid.ofRows
private theorem box12112_8_gram451_run0_eq : (box12112_8_gram449_right.bind (run row12112Orientation.signs 32 0x2164615442b3b2634263b3726532613251325461645143512130321054ba72857283b563b263b372b3626532b4326132513254617521432121304210321072857283b2634253b37265326132513275212130)) = box12112_8_gram451_run0 := by decide +kernel

private def box12112_8_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram451_run0.bind (run row12112Orientation.signs 9 0x2164615442b3b2634263b372653261325132))).map Grid.toRows)
private def box12112_8_gram451_run32 : Option (Grid 12) := box12112_8_gram451_run32Rows.map Grid.ofRows
private theorem box12112_8_gram451_run32_eq : (box12112_8_gram451_run0.bind (run row12112Orientation.signs 9 0x2164615442b3b2634263b372653261325132)) = box12112_8_gram451_run32 := by decide +kernel

private theorem box12112_8_gram451_run : box12112_8_gram449_right.bind (run row12112Orientation.signs 41 0x2164615442b3b2634263b3726532613251325461645143512130321054ba72857283b563b263b372b3626532b4326132513254617521432121304210321072857283b2634253b37265326132513275212130) = box12112_8_gram451_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x2164615442b3b2634263b3726532613251325461645143512130321054ba72857283b563b263b372b3626532b4326132513254617521432121304210321072857283b2634253b37265326132513275212130 box12112_8_gram451_run0_eq (box12112_8_gram451_run32_eq)

def box12112_8_gram451 : Tree 12 := .close 41 0x2164615442b3b2634263b3726532613251325461645143512130321054ba72857283b563b263b372b3626532b4326132513254617521432121304210321072857283b2634253b37265326132513275212130
private theorem box12112_8_gram451_checked : box12112_8_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram449_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram451_run (by decide +kernel)

def box12112_8_gram449 : Tree 12 := .split 17 0xb263b372b263b372b362b263b372b263b3724031b263b3724391b263936291626132 2 3 (88581309027744) box12112_8_gram450 box12112_8_gram451
private theorem box12112_8_gram449_checked : box12112_8_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram448_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram449_run box12112_8_gram449_left_eq box12112_8_gram449_right_eq box12112_8_gram450_checked box12112_8_gram451_checked

private def box12112_8_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram448_right.bind (run row12112Orientation.signs 21 0xb263b372b3624031b263b372b263b372b362439172857563b2637263b3727683b2639362916265326132))).map Grid.toRows)
private def box12112_8_gram452_run0 : Option (Grid 12) := box12112_8_gram452_run0Rows.map Grid.ofRows
private theorem box12112_8_gram452_run0_eq : (box12112_8_gram448_right.bind (run row12112Orientation.signs 21 0xb263b372b3624031b263b372b263b372b362439172857563b2637263b3727683b2639362916265326132)) = box12112_8_gram452_run0 := by decide +kernel

private theorem box12112_8_gram452_run : box12112_8_gram448_right.bind (run row12112Orientation.signs 21 0xb263b372b3624031b263b372b263b372b362439172857563b2637263b3727683b2639362916265326132) = box12112_8_gram452_run0 :=
  box12112_8_gram452_run0_eq

private def box12112_8_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram452_run0 0 0 2 3 (88581309027744) false).map Grid.toRows)
private def box12112_8_gram452_left : Option (Grid 12) := box12112_8_gram452_leftRows.map Grid.ofRows
private theorem box12112_8_gram452_left_eq : splitChild? row12112Orientation.signs box12112_8_gram452_run0 0 0 2 3 (88581309027744) false = box12112_8_gram452_left := by decide +kernel

private def box12112_8_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram452_run0 0 0 2 3 (88581309027744) true).map Grid.toRows)
private def box12112_8_gram452_right : Option (Grid 12) := box12112_8_gram452_rightRows.map Grid.ofRows
private theorem box12112_8_gram452_right_eq : splitChild? row12112Orientation.signs box12112_8_gram452_run0 0 0 2 3 (88581309027744) true = box12112_8_gram452_right := by decide +kernel

private def box12112_8_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram452_left.bind (run row12112Orientation.signs 12 0xb1a2a152a2b1a25151bab1a5b563b263b172b36265325132))).map Grid.toRows)
private def box12112_8_gram453_run0 : Option (Grid 12) := box12112_8_gram453_run0Rows.map Grid.ofRows
private theorem box12112_8_gram453_run0_eq : (box12112_8_gram452_left.bind (run row12112Orientation.signs 12 0xb1a2a152a2b1a25151bab1a5b563b263b172b36265325132)) = box12112_8_gram453_run0 := by decide +kernel

private theorem box12112_8_gram453_run : box12112_8_gram452_left.bind (run row12112Orientation.signs 12 0xb1a2a152a2b1a25151bab1a5b563b263b172b36265325132) = box12112_8_gram453_run0 :=
  box12112_8_gram453_run0_eq

def box12112_8_gram453 : Tree 12 := .close 12 0xb1a2a152a2b1a25151bab1a5b563b263b172b36265325132
private theorem box12112_8_gram453_checked : box12112_8_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram452_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram453_run (by decide +kernel)

private def box12112_8_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram452_right.bind (run row12112Orientation.signs 27 0xb194b982b172b962b43242b19271432142302130321072837183b873b2634253b372b172b3629162b432b13281324031432121304210))).map Grid.toRows)
private def box12112_8_gram454_run0 : Option (Grid 12) := box12112_8_gram454_run0Rows.map Grid.ofRows
private theorem box12112_8_gram454_run0_eq : (box12112_8_gram452_right.bind (run row12112Orientation.signs 27 0xb194b982b172b962b43242b19271432142302130321072837183b873b2634253b372b172b3629162b432b13281324031432121304210)) = box12112_8_gram454_run0 := by decide +kernel

private theorem box12112_8_gram454_run : box12112_8_gram452_right.bind (run row12112Orientation.signs 27 0xb194b982b172b962b43242b19271432142302130321072837183b873b2634253b372b172b3629162b432b13281324031432121304210) = box12112_8_gram454_run0 :=
  box12112_8_gram454_run0_eq

def box12112_8_gram454 : Tree 12 := .close 27 0xb194b982b172b962b43242b19271432142302130321072837183b873b2634253b372b172b3629162b432b13281324031432121304210
private theorem box12112_8_gram454_checked : box12112_8_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram452_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram454_run (by decide +kernel)

def box12112_8_gram452 : Tree 12 := .split 21 0xb263b372b3624031b263b372b263b372b362439172857563b2637263b3727683b2639362916265326132 2 3 (88581309027744) box12112_8_gram453 box12112_8_gram454
private theorem box12112_8_gram452_checked : box12112_8_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram448_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram452_run box12112_8_gram452_left_eq box12112_8_gram452_right_eq box12112_8_gram453_checked box12112_8_gram454_checked

def box12112_8_gram448 : Tree 12 := .split 1 0x7285 3 6 (97007395969161) box12112_8_gram449 box12112_8_gram452
private theorem box12112_8_gram448_checked : box12112_8_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram446_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram448_run box12112_8_gram448_left_eq box12112_8_gram448_right_eq box12112_8_gram449_checked box12112_8_gram452_checked

def box12112_8_gram446 : Tree 12 := .split 5 0xb120a194b06391626132 2 8 (-132498433680413) box12112_8_gram447 box12112_8_gram448
private theorem box12112_8_gram446_checked : box12112_8_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram436_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram446_run box12112_8_gram446_left_eq box12112_8_gram446_right_eq box12112_8_gram447_checked box12112_8_gram448_checked

def box12112_8_gram436 : Tree 12 := .split 7 0x9271917275215132516265326132 3 6 (84958179441322) box12112_8_gram437 box12112_8_gram446
private theorem box12112_8_gram436_checked : box12112_8_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram418_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram436_run box12112_8_gram436_left_eq box12112_8_gram436_right_eq box12112_8_gram437_checked box12112_8_gram446_checked

def box12112_8_gram418 : Tree 12 := .split 15 0x321072832130321021303210613021303210425365826032823172302130 3 6 (60859746385644) box12112_8_gram419 box12112_8_gram436
theorem box12112_8_gram418_checked : box12112_8_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram324_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram418_run box12112_8_gram418_left_eq box12112_8_gram418_right_eq box12112_8_gram419_checked box12112_8_gram436_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
