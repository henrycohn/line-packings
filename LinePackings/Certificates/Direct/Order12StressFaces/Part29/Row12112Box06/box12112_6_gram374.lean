module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_6_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram290_right.bind (run row12112Orientation.signs 20 0x72832130321021303210213032102130321021303210613021303210425365826032823172302130))).map Grid.toRows)
private def box12112_6_gram374_run0 : Option (Grid 12) := box12112_6_gram374_run0Rows.map Grid.ofRows
private theorem box12112_6_gram374_run0_eq : (box12112_6_gram290_right.bind (run row12112Orientation.signs 20 0x72832130321021303210213032102130321021303210613021303210425365826032823172302130)) = box12112_6_gram374_run0 := by decide +kernel

private theorem box12112_6_gram374_run : box12112_6_gram290_right.bind (run row12112Orientation.signs 20 0x72832130321021303210213032102130321021303210613021303210425365826032823172302130) = box12112_6_gram374_run0 :=
  box12112_6_gram374_run0_eq

private def box12112_6_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram374_run0 0 0 3 6 (60163015743189) false).map Grid.toRows)
private def box12112_6_gram374_left : Option (Grid 12) := box12112_6_gram374_leftRows.map Grid.ofRows
private theorem box12112_6_gram374_left_eq : splitChild? row12112Orientation.signs box12112_6_gram374_run0 0 0 3 6 (60163015743189) false = box12112_6_gram374_left := by decide +kernel

private def box12112_6_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram374_run0 0 0 3 6 (60163015743189) true).map Grid.toRows)
private def box12112_6_gram374_right : Option (Grid 12) := box12112_6_gram374_rightRows.map Grid.ofRows
private theorem box12112_6_gram374_right_eq : splitChild? row12112Orientation.signs box12112_6_gram374_run0 0 0 3 6 (60163015743189) true = box12112_6_gram374_right := by decide +kernel

private def box12112_6_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram374_left.bind (run row12112Orientation.signs 5 0x75215132516265326132))).map Grid.toRows)
private def box12112_6_gram375_run0 : Option (Grid 12) := box12112_6_gram375_run0Rows.map Grid.ofRows
private theorem box12112_6_gram375_run0_eq : (box12112_6_gram374_left.bind (run row12112Orientation.signs 5 0x75215132516265326132)) = box12112_6_gram375_run0 := by decide +kernel

private theorem box12112_6_gram375_run : box12112_6_gram374_left.bind (run row12112Orientation.signs 5 0x75215132516265326132) = box12112_6_gram375_run0 :=
  box12112_6_gram375_run0_eq

private def box12112_6_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram375_run0 0 0 3 6 (36010033564924) false).map Grid.toRows)
private def box12112_6_gram375_left : Option (Grid 12) := box12112_6_gram375_leftRows.map Grid.ofRows
private theorem box12112_6_gram375_left_eq : splitChild? row12112Orientation.signs box12112_6_gram375_run0 0 0 3 6 (36010033564924) false = box12112_6_gram375_left := by decide +kernel

private def box12112_6_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram375_run0 0 0 3 6 (36010033564924) true).map Grid.toRows)
private def box12112_6_gram375_right : Option (Grid 12) := box12112_6_gram375_rightRows.map Grid.ofRows
private theorem box12112_6_gram375_right_eq : splitChild? row12112Orientation.signs box12112_6_gram375_run0 0 0 3 6 (36010033564924) true = box12112_6_gram375_right := by decide +kernel

private def box12112_6_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram375_left.bind (run row12112Orientation.signs 4 0x9362927186326032))).map Grid.toRows)
private def box12112_6_gram376_run0 : Option (Grid 12) := box12112_6_gram376_run0Rows.map Grid.ofRows
private theorem box12112_6_gram376_run0_eq : (box12112_6_gram375_left.bind (run row12112Orientation.signs 4 0x9362927186326032)) = box12112_6_gram376_run0 := by decide +kernel

private theorem box12112_6_gram376_run : box12112_6_gram375_left.bind (run row12112Orientation.signs 4 0x9362927186326032) = box12112_6_gram376_run0 :=
  box12112_6_gram376_run0_eq

private def box12112_6_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram376_run0 0 0 2 8 (-132251167909161) false).map Grid.toRows)
private def box12112_6_gram376_left : Option (Grid 12) := box12112_6_gram376_leftRows.map Grid.ofRows
private theorem box12112_6_gram376_left_eq : splitChild? row12112Orientation.signs box12112_6_gram376_run0 0 0 2 8 (-132251167909161) false = box12112_6_gram376_left := by decide +kernel

private def box12112_6_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram376_run0 0 0 2 8 (-132251167909161) true).map Grid.toRows)
private def box12112_6_gram376_right : Option (Grid 12) := box12112_6_gram376_rightRows.map Grid.ofRows
private theorem box12112_6_gram376_right_eq : splitChild? row12112Orientation.signs box12112_6_gram376_run0 0 0 2 8 (-132251167909161) true = box12112_6_gram376_right := by decide +kernel

private def box12112_6_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram376_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_6_gram377_run0 : Option (Grid 12) := box12112_6_gram377_run0Rows.map Grid.ofRows
private theorem box12112_6_gram377_run0_eq : (box12112_6_gram376_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_6_gram377_run0 := by decide +kernel

private theorem box12112_6_gram377_run : box12112_6_gram376_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_6_gram377_run0 :=
  box12112_6_gram377_run0_eq

def box12112_6_gram377 : Tree 12 := .close 1 0x8032
private theorem box12112_6_gram377_checked : box12112_6_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram376_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram377_run (by decide +kernel)

private def box12112_6_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram376_right.bind (run row12112Orientation.signs 11 0x86909071703292719031728591838692958250828132))).map Grid.toRows)
private def box12112_6_gram378_run0 : Option (Grid 12) := box12112_6_gram378_run0Rows.map Grid.ofRows
private theorem box12112_6_gram378_run0_eq : (box12112_6_gram376_right.bind (run row12112Orientation.signs 11 0x86909071703292719031728591838692958250828132)) = box12112_6_gram378_run0 := by decide +kernel

private theorem box12112_6_gram378_run : box12112_6_gram376_right.bind (run row12112Orientation.signs 11 0x86909071703292719031728591838692958250828132) = box12112_6_gram378_run0 :=
  box12112_6_gram378_run0_eq

private def box12112_6_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram378_run0 0 0 3 6 (23933542475792) false).map Grid.toRows)
private def box12112_6_gram378_left : Option (Grid 12) := box12112_6_gram378_leftRows.map Grid.ofRows
private theorem box12112_6_gram378_left_eq : splitChild? row12112Orientation.signs box12112_6_gram378_run0 0 0 3 6 (23933542475792) false = box12112_6_gram378_left := by decide +kernel

private def box12112_6_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram378_run0 0 0 3 6 (23933542475792) true).map Grid.toRows)
private def box12112_6_gram378_right : Option (Grid 12) := box12112_6_gram378_rightRows.map Grid.ofRows
private theorem box12112_6_gram378_right_eq : splitChild? row12112Orientation.signs box12112_6_gram378_run0 0 0 3 6 (23933542475792) true = box12112_6_gram378_right := by decide +kernel

private def box12112_6_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram378_left.bind (run row12112Orientation.signs 32 0x819661949183936281628690648060989286806390528491907140318690928691837063936290524391907186909286768391839063706350639562936286327632653261326032))).map Grid.toRows)
private def box12112_6_gram379_run0 : Option (Grid 12) := box12112_6_gram379_run0Rows.map Grid.ofRows
private theorem box12112_6_gram379_run0_eq : (box12112_6_gram378_left.bind (run row12112Orientation.signs 32 0x819661949183936281628690648060989286806390528491907140318690928691837063936290524391907186909286768391839063706350639562936286327632653261326032)) = box12112_6_gram379_run0 := by decide +kernel

private def box12112_6_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram379_run0.bind (run row12112Orientation.signs 4 0x8196619491839362))).map Grid.toRows)
private def box12112_6_gram379_run32 : Option (Grid 12) := box12112_6_gram379_run32Rows.map Grid.ofRows
private theorem box12112_6_gram379_run32_eq : (box12112_6_gram379_run0.bind (run row12112Orientation.signs 4 0x8196619491839362)) = box12112_6_gram379_run32 := by decide +kernel

private theorem box12112_6_gram379_run : box12112_6_gram378_left.bind (run row12112Orientation.signs 36 0x819661949183936281628690648060989286806390528491907140318690928691837063936290524391907186909286768391839063706350639562936286327632653261326032) = box12112_6_gram379_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x819661949183936281628690648060989286806390528491907140318690928691837063936290524391907186909286768391839063706350639562936286327632653261326032 box12112_6_gram379_run0_eq (box12112_6_gram379_run32_eq)

def box12112_6_gram379 : Tree 12 := .close 36 0x819661949183936281628690648060989286806390528491907140318690928691837063936290524391907186909286768391839063706350639562936286327632653261326032
private theorem box12112_6_gram379_checked : box12112_6_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram378_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram379_run (by decide +kernel)

private def box12112_6_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram378_right.bind (run row12112Orientation.signs 23 0x80638690806386908063869080638690806386908063869090717063936292717683918393629062653261326032))).map Grid.toRows)
private def box12112_6_gram380_run0 : Option (Grid 12) := box12112_6_gram380_run0Rows.map Grid.ofRows
private theorem box12112_6_gram380_run0_eq : (box12112_6_gram378_right.bind (run row12112Orientation.signs 23 0x80638690806386908063869080638690806386908063869090717063936292717683918393629062653261326032)) = box12112_6_gram380_run0 := by decide +kernel

private theorem box12112_6_gram380_run : box12112_6_gram378_right.bind (run row12112Orientation.signs 23 0x80638690806386908063869080638690806386908063869090717063936292717683918393629062653261326032) = box12112_6_gram380_run0 :=
  box12112_6_gram380_run0_eq

private def box12112_6_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram380_run0 0 0 2 8 (-121602877446936) false).map Grid.toRows)
private def box12112_6_gram380_left : Option (Grid 12) := box12112_6_gram380_leftRows.map Grid.ofRows
private theorem box12112_6_gram380_left_eq : splitChild? row12112Orientation.signs box12112_6_gram380_run0 0 0 2 8 (-121602877446936) false = box12112_6_gram380_left := by decide +kernel

private def box12112_6_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram380_run0 0 0 2 8 (-121602877446936) true).map Grid.toRows)
private def box12112_6_gram380_right : Option (Grid 12) := box12112_6_gram380_rightRows.map Grid.ofRows
private theorem box12112_6_gram380_right_eq : splitChild? row12112Orientation.signs box12112_6_gram380_run0 0 0 2 8 (-121602877446936) true = box12112_6_gram380_right := by decide +kernel

private def box12112_6_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram380_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_6_gram381_run0 : Option (Grid 12) := box12112_6_gram381_run0Rows.map Grid.ofRows
private theorem box12112_6_gram381_run0_eq : (box12112_6_gram380_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_6_gram381_run0 := by decide +kernel

private theorem box12112_6_gram381_run : box12112_6_gram380_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_6_gram381_run0 :=
  box12112_6_gram381_run0_eq

def box12112_6_gram381 : Tree 12 := .close 3 0x829692868632
private theorem box12112_6_gram381_checked : box12112_6_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram380_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram381_run (by decide +kernel)

private def box12112_6_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram380_right.bind (run row12112Orientation.signs 32 0x6194645365824321869042105496429692869065806395826582403186906480928690658063506395826582439192719071403186909065918350639582658293624391927192869183508281328690))).map Grid.toRows)
private def box12112_6_gram382_run0 : Option (Grid 12) := box12112_6_gram382_run0Rows.map Grid.ofRows
private theorem box12112_6_gram382_run0_eq : (box12112_6_gram380_right.bind (run row12112Orientation.signs 32 0x6194645365824321869042105496429692869065806395826582403186906480928690658063506395826582439192719071403186909065918350639582658293624391927192869183508281328690)) = box12112_6_gram382_run0 := by decide +kernel

private def box12112_6_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram382_run0.bind (run row12112Orientation.signs 8 0x61946453658243218690421054964296))).map Grid.toRows)
private def box12112_6_gram382_run32 : Option (Grid 12) := box12112_6_gram382_run32Rows.map Grid.ofRows
private theorem box12112_6_gram382_run32_eq : (box12112_6_gram382_run0.bind (run row12112Orientation.signs 8 0x61946453658243218690421054964296)) = box12112_6_gram382_run32 := by decide +kernel

private theorem box12112_6_gram382_run : box12112_6_gram380_right.bind (run row12112Orientation.signs 40 0x6194645365824321869042105496429692869065806395826582403186906480928690658063506395826582439192719071403186909065918350639582658293624391927192869183508281328690) = box12112_6_gram382_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x6194645365824321869042105496429692869065806395826582403186906480928690658063506395826582439192719071403186909065918350639582658293624391927192869183508281328690 box12112_6_gram382_run0_eq (box12112_6_gram382_run32_eq)

def box12112_6_gram382 : Tree 12 := .close 40 0x6194645365824321869042105496429692869065806395826582403186906480928690658063506395826582439192719071403186909065918350639582658293624391927192869183508281328690
private theorem box12112_6_gram382_checked : box12112_6_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram380_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram382_run (by decide +kernel)

def box12112_6_gram380 : Tree 12 := .split 23 0x80638690806386908063869080638690806386908063869090717063936292717683918393629062653261326032 2 8 (-121602877446936) box12112_6_gram381 box12112_6_gram382
private theorem box12112_6_gram380_checked : box12112_6_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram378_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram380_run box12112_6_gram380_left_eq box12112_6_gram380_right_eq box12112_6_gram381_checked box12112_6_gram382_checked

def box12112_6_gram378 : Tree 12 := .split 11 0x86909071703292719031728591838692958250828132 3 6 (23933542475792) box12112_6_gram379 box12112_6_gram380
private theorem box12112_6_gram378_checked : box12112_6_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram376_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram378_run box12112_6_gram378_left_eq box12112_6_gram378_right_eq box12112_6_gram379_checked box12112_6_gram380_checked

def box12112_6_gram376 : Tree 12 := .split 4 0x9362927186326032 2 8 (-132251167909161) box12112_6_gram377 box12112_6_gram378
private theorem box12112_6_gram376_checked : box12112_6_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram375_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram376_run box12112_6_gram376_left_eq box12112_6_gram376_right_eq box12112_6_gram377_checked box12112_6_gram378_checked

private def box12112_6_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram375_right.bind (run row12112Orientation.signs 2 0xb1628673))).map Grid.toRows)
private def box12112_6_gram383_run0 : Option (Grid 12) := box12112_6_gram383_run0Rows.map Grid.ofRows
private theorem box12112_6_gram383_run0_eq : (box12112_6_gram375_right.bind (run row12112Orientation.signs 2 0xb1628673)) = box12112_6_gram383_run0 := by decide +kernel

private theorem box12112_6_gram383_run : box12112_6_gram375_right.bind (run row12112Orientation.signs 2 0xb1628673) = box12112_6_gram383_run0 :=
  box12112_6_gram383_run0_eq

private def box12112_6_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram383_run0 0 0 2 8 (-132251167909161) false).map Grid.toRows)
private def box12112_6_gram383_left : Option (Grid 12) := box12112_6_gram383_leftRows.map Grid.ofRows
private theorem box12112_6_gram383_left_eq : splitChild? row12112Orientation.signs box12112_6_gram383_run0 0 0 2 8 (-132251167909161) false = box12112_6_gram383_left := by decide +kernel

private def box12112_6_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram383_run0 0 0 2 8 (-132251167909161) true).map Grid.toRows)
private def box12112_6_gram383_right : Option (Grid 12) := box12112_6_gram383_rightRows.map Grid.ofRows
private theorem box12112_6_gram383_right_eq : splitChild? row12112Orientation.signs box12112_6_gram383_run0 0 0 2 8 (-132251167909161) true = box12112_6_gram383_right := by decide +kernel

private def box12112_6_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram383_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_6_gram384_run0 : Option (Grid 12) := box12112_6_gram384_run0Rows.map Grid.ofRows
private theorem box12112_6_gram384_run0_eq : (box12112_6_gram383_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_6_gram384_run0 := by decide +kernel

private theorem box12112_6_gram384_run : box12112_6_gram383_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_6_gram384_run0 :=
  box12112_6_gram384_run0_eq

def box12112_6_gram384 : Tree 12 := .close 1 0x8032
private theorem box12112_6_gram384_checked : box12112_6_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram383_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram384_run (by decide +kernel)

private def box12112_6_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram383_right.bind (run row12112Orientation.signs 3 0x927172858132))).map Grid.toRows)
private def box12112_6_gram385_run0 : Option (Grid 12) := box12112_6_gram385_run0Rows.map Grid.ofRows
private theorem box12112_6_gram385_run0_eq : (box12112_6_gram383_right.bind (run row12112Orientation.signs 3 0x927172858132)) = box12112_6_gram385_run0 := by decide +kernel

private theorem box12112_6_gram385_run : box12112_6_gram383_right.bind (run row12112Orientation.signs 3 0x927172858132) = box12112_6_gram385_run0 :=
  box12112_6_gram385_run0_eq

private def box12112_6_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram385_run0 0 0 3 6 (48086524654056) false).map Grid.toRows)
private def box12112_6_gram385_left : Option (Grid 12) := box12112_6_gram385_leftRows.map Grid.ofRows
private theorem box12112_6_gram385_left_eq : splitChild? row12112Orientation.signs box12112_6_gram385_run0 0 0 3 6 (48086524654056) false = box12112_6_gram385_left := by decide +kernel

private def box12112_6_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram385_run0 0 0 3 6 (48086524654056) true).map Grid.toRows)
private def box12112_6_gram385_right : Option (Grid 12) := box12112_6_gram385_rightRows.map Grid.ofRows
private theorem box12112_6_gram385_right_eq : splitChild? row12112Orientation.signs box12112_6_gram385_run0 0 0 3 6 (48086524654056) true = box12112_6_gram385_right := by decide +kernel

private def box12112_6_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram385_left.bind (run row12112Orientation.signs 8 0x90717063a19476839183936290626032))).map Grid.toRows)
private def box12112_6_gram386_run0 : Option (Grid 12) := box12112_6_gram386_run0Rows.map Grid.ofRows
private theorem box12112_6_gram386_run0_eq : (box12112_6_gram385_left.bind (run row12112Orientation.signs 8 0x90717063a19476839183936290626032)) = box12112_6_gram386_run0 := by decide +kernel

private theorem box12112_6_gram386_run : box12112_6_gram385_left.bind (run row12112Orientation.signs 8 0x90717063a19476839183936290626032) = box12112_6_gram386_run0 :=
  box12112_6_gram386_run0_eq

private def box12112_6_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram386_run0 0 0 2 8 (-121602877446936) false).map Grid.toRows)
private def box12112_6_gram386_left : Option (Grid 12) := box12112_6_gram386_leftRows.map Grid.ofRows
private theorem box12112_6_gram386_left_eq : splitChild? row12112Orientation.signs box12112_6_gram386_run0 0 0 2 8 (-121602877446936) false = box12112_6_gram386_left := by decide +kernel

private def box12112_6_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram386_run0 0 0 2 8 (-121602877446936) true).map Grid.toRows)
private def box12112_6_gram386_right : Option (Grid 12) := box12112_6_gram386_rightRows.map Grid.ofRows
private theorem box12112_6_gram386_right_eq : splitChild? row12112Orientation.signs box12112_6_gram386_run0 0 0 2 8 (-121602877446936) true = box12112_6_gram386_right := by decide +kernel

private def box12112_6_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram386_left.bind (run row12112Orientation.signs 16 0x9183816386928192917293629271619892867285728391837183863281328690))).map Grid.toRows)
private def box12112_6_gram387_run0 : Option (Grid 12) := box12112_6_gram387_run0Rows.map Grid.ofRows
private theorem box12112_6_gram387_run0_eq : (box12112_6_gram386_left.bind (run row12112Orientation.signs 16 0x9183816386928192917293629271619892867285728391837183863281328690)) = box12112_6_gram387_run0 := by decide +kernel

private theorem box12112_6_gram387_run : box12112_6_gram386_left.bind (run row12112Orientation.signs 16 0x9183816386928192917293629271619892867285728391837183863281328690) = box12112_6_gram387_run0 :=
  box12112_6_gram387_run0_eq

def box12112_6_gram387 : Tree 12 := .close 16 0x9183816386928192917293629271619892867285728391837183863281328690
private theorem box12112_6_gram387_checked : box12112_6_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram386_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram387_run (by decide +kernel)

private def box12112_6_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram386_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_6_gram388_run0 : Option (Grid 12) := box12112_6_gram388_run0Rows.map Grid.ofRows
private theorem box12112_6_gram388_run0_eq : (box12112_6_gram386_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_6_gram388_run0 := by decide +kernel

private theorem box12112_6_gram388_run : box12112_6_gram386_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263) = box12112_6_gram388_run0 :=
  box12112_6_gram388_run0_eq

private def box12112_6_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram388_run0 0 0 2 3 (88089678144619) false).map Grid.toRows)
private def box12112_6_gram388_left : Option (Grid 12) := box12112_6_gram388_leftRows.map Grid.ofRows
private theorem box12112_6_gram388_left_eq : splitChild? row12112Orientation.signs box12112_6_gram388_run0 0 0 2 3 (88089678144619) false = box12112_6_gram388_left := by decide +kernel

private def box12112_6_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram388_run0 0 0 2 3 (88089678144619) true).map Grid.toRows)
private def box12112_6_gram388_right : Option (Grid 12) := box12112_6_gram388_rightRows.map Grid.ofRows
private theorem box12112_6_gram388_right_eq : splitChild? row12112Orientation.signs box12112_6_gram388_run0 0 0 2 3 (88089678144619) true = box12112_6_gram388_right := by decide +kernel

private def box12112_6_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram388_left.bind (run row12112Orientation.signs 20 0x91a491838173a1b271b2b1729362a152a2b1a251b1a57183b563b263b372b1728152653251322130))).map Grid.toRows)
private def box12112_6_gram389_run0 : Option (Grid 12) := box12112_6_gram389_run0Rows.map Grid.ofRows
private theorem box12112_6_gram389_run0_eq : (box12112_6_gram388_left.bind (run row12112Orientation.signs 20 0x91a491838173a1b271b2b1729362a152a2b1a251b1a57183b563b263b372b1728152653251322130)) = box12112_6_gram389_run0 := by decide +kernel

private theorem box12112_6_gram389_run : box12112_6_gram388_left.bind (run row12112Orientation.signs 20 0x91a491838173a1b271b2b1729362a152a2b1a251b1a57183b563b263b372b1728152653251322130) = box12112_6_gram389_run0 :=
  box12112_6_gram389_run0_eq

def box12112_6_gram389 : Tree 12 := .close 20 0x91a491838173a1b271b2b1729362a152a2b1a251b1a57183b563b263b372b1728152653251322130
private theorem box12112_6_gram389_checked : box12112_6_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram388_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram389_run (by decide +kernel)

private def box12112_6_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram388_right.bind (run row12112Orientation.signs 8 0x61988196918386328132613286902130))).map Grid.toRows)
private def box12112_6_gram390_run0 : Option (Grid 12) := box12112_6_gram390_run0Rows.map Grid.ofRows
private theorem box12112_6_gram390_run0_eq : (box12112_6_gram388_right.bind (run row12112Orientation.signs 8 0x61988196918386328132613286902130)) = box12112_6_gram390_run0 := by decide +kernel

private theorem box12112_6_gram390_run : box12112_6_gram388_right.bind (run row12112Orientation.signs 8 0x61988196918386328132613286902130) = box12112_6_gram390_run0 :=
  box12112_6_gram390_run0_eq

def box12112_6_gram390 : Tree 12 := .close 8 0x61988196918386328132613286902130
private theorem box12112_6_gram390_checked : box12112_6_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram388_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram390_run (by decide +kernel)

def box12112_6_gram388 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263 2 3 (88089678144619) box12112_6_gram389 box12112_6_gram390
private theorem box12112_6_gram388_checked : box12112_6_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram386_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram388_run box12112_6_gram388_left_eq box12112_6_gram388_right_eq box12112_6_gram389_checked box12112_6_gram390_checked

def box12112_6_gram386 : Tree 12 := .split 8 0x90717063a19476839183936290626032 2 8 (-121602877446936) box12112_6_gram387 box12112_6_gram388
private theorem box12112_6_gram386_checked : box12112_6_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram386_run box12112_6_gram386_left_eq box12112_6_gram386_right_eq box12112_6_gram387_checked box12112_6_gram388_checked

private def box12112_6_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram385_right.bind (run row12112Orientation.signs 25 0xb263b37264804210b263b3724031b263b3724391869090719183b2637063b3729362927176839183b2639362906261326032))).map Grid.toRows)
private def box12112_6_gram391_run0 : Option (Grid 12) := box12112_6_gram391_run0Rows.map Grid.ofRows
private theorem box12112_6_gram391_run0_eq : (box12112_6_gram385_right.bind (run row12112Orientation.signs 25 0xb263b37264804210b263b3724031b263b3724391869090719183b2637063b3729362927176839183b2639362906261326032)) = box12112_6_gram391_run0 := by decide +kernel

private theorem box12112_6_gram391_run : box12112_6_gram385_right.bind (run row12112Orientation.signs 25 0xb263b37264804210b263b3724031b263b3724391869090719183b2637063b3729362927176839183b2639362906261326032) = box12112_6_gram391_run0 :=
  box12112_6_gram391_run0_eq

private def box12112_6_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram391_run0 0 0 2 8 (-121602877446936) false).map Grid.toRows)
private def box12112_6_gram391_left : Option (Grid 12) := box12112_6_gram391_leftRows.map Grid.ofRows
private theorem box12112_6_gram391_left_eq : splitChild? row12112Orientation.signs box12112_6_gram391_run0 0 0 2 8 (-121602877446936) false = box12112_6_gram391_left := by decide +kernel

private def box12112_6_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram391_run0 0 0 2 8 (-121602877446936) true).map Grid.toRows)
private def box12112_6_gram391_right : Option (Grid 12) := box12112_6_gram391_rightRows.map Grid.ofRows
private theorem box12112_6_gram391_right_eq : splitChild? row12112Orientation.signs box12112_6_gram391_run0 0 0 2 8 (-121602877446936) true = box12112_6_gram391_right := by decide +kernel

private def box12112_6_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram391_left.bind (run row12112Orientation.signs 25 0x6194645365824391869054ba9183b563b37293629062b43243919271907142969286728572839183b2636582b37286328132))).map Grid.toRows)
private def box12112_6_gram392_run0 : Option (Grid 12) := box12112_6_gram392_run0Rows.map Grid.ofRows
private theorem box12112_6_gram392_run0_eq : (box12112_6_gram391_left.bind (run row12112Orientation.signs 25 0x6194645365824391869054ba9183b563b37293629062b43243919271907142969286728572839183b2636582b37286328132)) = box12112_6_gram392_run0 := by decide +kernel

private theorem box12112_6_gram392_run : box12112_6_gram391_left.bind (run row12112Orientation.signs 25 0x6194645365824391869054ba9183b563b37293629062b43243919271907142969286728572839183b2636582b37286328132) = box12112_6_gram392_run0 :=
  box12112_6_gram392_run0_eq

def box12112_6_gram392 : Tree 12 := .close 25 0x6194645365824391869054ba9183b563b37293629062b43243919271907142969286728572839183b2636582b37286328132
private theorem box12112_6_gram392_checked : box12112_6_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram391_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram392_run (by decide +kernel)

private def box12112_6_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram391_right.bind (run row12112Orientation.signs 4 0xb263b372b263b372))).map Grid.toRows)
private def box12112_6_gram393_run0 : Option (Grid 12) := box12112_6_gram393_run0Rows.map Grid.ofRows
private theorem box12112_6_gram393_run0_eq : (box12112_6_gram391_right.bind (run row12112Orientation.signs 4 0xb263b372b263b372)) = box12112_6_gram393_run0 := by decide +kernel

private theorem box12112_6_gram393_run : box12112_6_gram391_right.bind (run row12112Orientation.signs 4 0xb263b372b263b372) = box12112_6_gram393_run0 :=
  box12112_6_gram393_run0_eq

private def box12112_6_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram393_run0 0 0 2 3 (88089678144619) false).map Grid.toRows)
private def box12112_6_gram393_left : Option (Grid 12) := box12112_6_gram393_leftRows.map Grid.ofRows
private theorem box12112_6_gram393_left_eq : splitChild? row12112Orientation.signs box12112_6_gram393_run0 0 0 2 3 (88089678144619) false = box12112_6_gram393_left := by decide +kernel

private def box12112_6_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram393_run0 0 0 2 3 (88089678144619) true).map Grid.toRows)
private def box12112_6_gram393_right : Option (Grid 12) := box12112_6_gram393_rightRows.map Grid.ofRows
private theorem box12112_6_gram393_right_eq : splitChild? row12112Orientation.signs box12112_6_gram393_run0 0 0 2 3 (88089678144619) true = box12112_6_gram393_right := by decide +kernel

private def box12112_6_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram393_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b372b1729362653251322130))).map Grid.toRows)
private def box12112_6_gram394_run0 : Option (Grid 12) := box12112_6_gram394_run0Rows.map Grid.ofRows
private theorem box12112_6_gram394_run0_eq : (box12112_6_gram393_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b372b1729362653251322130)) = box12112_6_gram394_run0 := by decide +kernel

private theorem box12112_6_gram394_run : box12112_6_gram393_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b372b1729362653251322130) = box12112_6_gram394_run0 :=
  box12112_6_gram394_run0_eq

def box12112_6_gram394 : Tree 12 := .close 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b372b1729362653251322130
private theorem box12112_6_gram394_checked : box12112_6_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram393_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram394_run (by decide +kernel)

private def box12112_6_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram393_right.bind (run row12112Orientation.signs 9 0x619464326132432142104296928686322130))).map Grid.toRows)
private def box12112_6_gram395_run0 : Option (Grid 12) := box12112_6_gram395_run0Rows.map Grid.ofRows
private theorem box12112_6_gram395_run0_eq : (box12112_6_gram393_right.bind (run row12112Orientation.signs 9 0x619464326132432142104296928686322130)) = box12112_6_gram395_run0 := by decide +kernel

private theorem box12112_6_gram395_run : box12112_6_gram393_right.bind (run row12112Orientation.signs 9 0x619464326132432142104296928686322130) = box12112_6_gram395_run0 :=
  box12112_6_gram395_run0_eq

def box12112_6_gram395 : Tree 12 := .close 9 0x619464326132432142104296928686322130
private theorem box12112_6_gram395_checked : box12112_6_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram395_run (by decide +kernel)

def box12112_6_gram393 : Tree 12 := .split 4 0xb263b372b263b372 2 3 (88089678144619) box12112_6_gram394 box12112_6_gram395
private theorem box12112_6_gram393_checked : box12112_6_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram391_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram393_run box12112_6_gram393_left_eq box12112_6_gram393_right_eq box12112_6_gram394_checked box12112_6_gram395_checked

def box12112_6_gram391 : Tree 12 := .split 25 0xb263b37264804210b263b3724031b263b3724391869090719183b2637063b3729362927176839183b2639362906261326032 2 8 (-121602877446936) box12112_6_gram392 box12112_6_gram393
private theorem box12112_6_gram391_checked : box12112_6_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram385_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram391_run box12112_6_gram391_left_eq box12112_6_gram391_right_eq box12112_6_gram392_checked box12112_6_gram393_checked

def box12112_6_gram385 : Tree 12 := .split 3 0x927172858132 3 6 (48086524654056) box12112_6_gram386 box12112_6_gram391
private theorem box12112_6_gram385_checked : box12112_6_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram383_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram385_run box12112_6_gram385_left_eq box12112_6_gram385_right_eq box12112_6_gram386_checked box12112_6_gram391_checked

def box12112_6_gram383 : Tree 12 := .split 2 0xb1628673 2 8 (-132251167909161) box12112_6_gram384 box12112_6_gram385
private theorem box12112_6_gram383_checked : box12112_6_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram375_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram383_run box12112_6_gram383_left_eq box12112_6_gram383_right_eq box12112_6_gram384_checked box12112_6_gram385_checked

def box12112_6_gram375 : Tree 12 := .split 5 0x75215132516265326132 3 6 (36010033564924) box12112_6_gram376 box12112_6_gram383
private theorem box12112_6_gram375_checked : box12112_6_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram374_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram375_run box12112_6_gram375_left_eq box12112_6_gram375_right_eq box12112_6_gram376_checked box12112_6_gram383_checked

private def box12112_6_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram374_right.bind (run row12112Orientation.signs 8 0x91727521513292715120506365326032))).map Grid.toRows)
private def box12112_6_gram396_run0 : Option (Grid 12) := box12112_6_gram396_run0Rows.map Grid.ofRows
private theorem box12112_6_gram396_run0_eq : (box12112_6_gram374_right.bind (run row12112Orientation.signs 8 0x91727521513292715120506365326032)) = box12112_6_gram396_run0 := by decide +kernel

private theorem box12112_6_gram396_run : box12112_6_gram374_right.bind (run row12112Orientation.signs 8 0x91727521513292715120506365326032) = box12112_6_gram396_run0 :=
  box12112_6_gram396_run0_eq

private def box12112_6_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram396_run0 0 0 3 6 (84315997921454) false).map Grid.toRows)
private def box12112_6_gram396_left : Option (Grid 12) := box12112_6_gram396_leftRows.map Grid.ofRows
private theorem box12112_6_gram396_left_eq : splitChild? row12112Orientation.signs box12112_6_gram396_run0 0 0 3 6 (84315997921454) false = box12112_6_gram396_left := by decide +kernel

private def box12112_6_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram396_run0 0 0 3 6 (84315997921454) true).map Grid.toRows)
private def box12112_6_gram396_right : Option (Grid 12) := box12112_6_gram396_rightRows.map Grid.ofRows
private theorem box12112_6_gram396_right_eq : splitChild? row12112Orientation.signs box12112_6_gram396_run0 0 0 3 6 (84315997921454) true = box12112_6_gram396_right := by decide +kernel

private def box12112_6_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram396_left.bind (run row12112Orientation.signs 2 0xb120b063))).map Grid.toRows)
private def box12112_6_gram397_run0 : Option (Grid 12) := box12112_6_gram397_run0Rows.map Grid.ofRows
private theorem box12112_6_gram397_run0_eq : (box12112_6_gram396_left.bind (run row12112Orientation.signs 2 0xb120b063)) = box12112_6_gram397_run0 := by decide +kernel

private theorem box12112_6_gram397_run : box12112_6_gram396_left.bind (run row12112Orientation.signs 2 0xb120b063) = box12112_6_gram397_run0 :=
  box12112_6_gram397_run0_eq

private def box12112_6_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram397_run0 0 0 2 8 (-132251167909161) false).map Grid.toRows)
private def box12112_6_gram397_left : Option (Grid 12) := box12112_6_gram397_leftRows.map Grid.ofRows
private theorem box12112_6_gram397_left_eq : splitChild? row12112Orientation.signs box12112_6_gram397_run0 0 0 2 8 (-132251167909161) false = box12112_6_gram397_left := by decide +kernel

private def box12112_6_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram397_run0 0 0 2 8 (-132251167909161) true).map Grid.toRows)
private def box12112_6_gram397_right : Option (Grid 12) := box12112_6_gram397_rightRows.map Grid.ofRows
private theorem box12112_6_gram397_right_eq : splitChild? row12112Orientation.signs box12112_6_gram397_run0 0 0 2 8 (-132251167909161) true = box12112_6_gram397_right := by decide +kernel

private def box12112_6_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram397_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_6_gram398_run0 : Option (Grid 12) := box12112_6_gram398_run0Rows.map Grid.ofRows
private theorem box12112_6_gram398_run0_eq : (box12112_6_gram397_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_6_gram398_run0 := by decide +kernel

private theorem box12112_6_gram398_run : box12112_6_gram397_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_6_gram398_run0 :=
  box12112_6_gram398_run0_eq

def box12112_6_gram398 : Tree 12 := .close 1 0x8032
private theorem box12112_6_gram398_checked : box12112_6_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram397_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram398_run (by decide +kernel)

private def box12112_6_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram397_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_6_gram399_run0 : Option (Grid 12) := box12112_6_gram399_run0Rows.map Grid.ofRows
private theorem box12112_6_gram399_run0_eq : (box12112_6_gram397_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_6_gram399_run0 := by decide +kernel

private theorem box12112_6_gram399_run : box12112_6_gram397_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_6_gram399_run0 :=
  box12112_6_gram399_run0_eq

private def box12112_6_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram399_run0 0 0 3 6 (72239506832321) false).map Grid.toRows)
private def box12112_6_gram399_left : Option (Grid 12) := box12112_6_gram399_leftRows.map Grid.ofRows
private theorem box12112_6_gram399_left_eq : splitChild? row12112Orientation.signs box12112_6_gram399_run0 0 0 3 6 (72239506832321) false = box12112_6_gram399_left := by decide +kernel

private def box12112_6_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram399_run0 0 0 3 6 (72239506832321) true).map Grid.toRows)
private def box12112_6_gram399_right : Option (Grid 12) := box12112_6_gram399_rightRows.map Grid.ofRows
private theorem box12112_6_gram399_right_eq : splitChild? row12112Orientation.signs box12112_6_gram399_run0 0 0 3 6 (72239506832321) true = box12112_6_gram399_right := by decide +kernel

private def box12112_6_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram399_left.bind (run row12112Orientation.signs 13 0xb263b37240317683b263b372439193629271b263916261326032))).map Grid.toRows)
private def box12112_6_gram400_run0 : Option (Grid 12) := box12112_6_gram400_run0Rows.map Grid.ofRows
private theorem box12112_6_gram400_run0_eq : (box12112_6_gram399_left.bind (run row12112Orientation.signs 13 0xb263b37240317683b263b372439193629271b263916261326032)) = box12112_6_gram400_run0 := by decide +kernel

private theorem box12112_6_gram400_run : box12112_6_gram399_left.bind (run row12112Orientation.signs 13 0xb263b37240317683b263b372439193629271b263916261326032) = box12112_6_gram400_run0 :=
  box12112_6_gram400_run0_eq

private def box12112_6_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram400_run0 0 0 2 8 (-121602877446936) false).map Grid.toRows)
private def box12112_6_gram400_left : Option (Grid 12) := box12112_6_gram400_leftRows.map Grid.ofRows
private theorem box12112_6_gram400_left_eq : splitChild? row12112Orientation.signs box12112_6_gram400_run0 0 0 2 8 (-121602877446936) false = box12112_6_gram400_left := by decide +kernel

private def box12112_6_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram400_run0 0 0 2 8 (-121602877446936) true).map Grid.toRows)
private def box12112_6_gram400_right : Option (Grid 12) := box12112_6_gram400_rightRows.map Grid.ofRows
private theorem box12112_6_gram400_right_eq : splitChild? row12112Orientation.signs box12112_6_gram400_run0 0 0 2 8 (-121602877446936) true = box12112_6_gram400_right := by decide +kernel

private def box12112_6_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram400_left.bind (run row12112Orientation.signs 32 0xb241b42142304296b194b172b962b43240314321643042104296b263b972b3724391403164307285b263b372917293624391927175217285728391837183b263b3728132))).map Grid.toRows)
private def box12112_6_gram401_run0 : Option (Grid 12) := box12112_6_gram401_run0Rows.map Grid.ofRows
private theorem box12112_6_gram401_run0_eq : (box12112_6_gram400_left.bind (run row12112Orientation.signs 32 0xb241b42142304296b194b172b962b43240314321643042104296b263b972b3724391403164307285b263b372917293624391927175217285728391837183b263b3728132)) = box12112_6_gram401_run0 := by decide +kernel

private def box12112_6_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram401_run0.bind (run row12112Orientation.signs 2 0xb241b421))).map Grid.toRows)
private def box12112_6_gram401_run32 : Option (Grid 12) := box12112_6_gram401_run32Rows.map Grid.ofRows
private theorem box12112_6_gram401_run32_eq : (box12112_6_gram401_run0.bind (run row12112Orientation.signs 2 0xb241b421)) = box12112_6_gram401_run32 := by decide +kernel

private theorem box12112_6_gram401_run : box12112_6_gram400_left.bind (run row12112Orientation.signs 34 0xb241b42142304296b194b172b962b43240314321643042104296b263b972b3724391403164307285b263b372917293624391927175217285728391837183b263b3728132) = box12112_6_gram401_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb241b42142304296b194b172b962b43240314321643042104296b263b972b3724391403164307285b263b372917293624391927175217285728391837183b263b3728132 box12112_6_gram401_run0_eq (box12112_6_gram401_run32_eq)

def box12112_6_gram401 : Tree 12 := .close 34 0xb241b42142304296b194b172b962b43240314321643042104296b263b972b3724391403164307285b263b372917293624391927175217285728391837183b263b3728132
private theorem box12112_6_gram401_checked : box12112_6_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram400_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram401_run (by decide +kernel)

private def box12112_6_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram400_right.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_6_gram402_run0 : Option (Grid 12) := box12112_6_gram402_run0Rows.map Grid.ofRows
private theorem box12112_6_gram402_run0_eq : (box12112_6_gram400_right.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_6_gram402_run0 := by decide +kernel

private theorem box12112_6_gram402_run : box12112_6_gram400_right.bind (run row12112Orientation.signs 2 0xb263b372) = box12112_6_gram402_run0 :=
  box12112_6_gram402_run0_eq

private def box12112_6_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram402_run0 0 0 2 3 (88089678144619) false).map Grid.toRows)
private def box12112_6_gram402_left : Option (Grid 12) := box12112_6_gram402_leftRows.map Grid.ofRows
private theorem box12112_6_gram402_left_eq : splitChild? row12112Orientation.signs box12112_6_gram402_run0 0 0 2 3 (88089678144619) false = box12112_6_gram402_left := by decide +kernel

private def box12112_6_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram402_run0 0 0 2 3 (88089678144619) true).map Grid.toRows)
private def box12112_6_gram402_right : Option (Grid 12) := box12112_6_gram402_rightRows.map Grid.ofRows
private theorem box12112_6_gram402_right_eq : splitChild? row12112Orientation.signs box12112_6_gram402_run0 0 0 2 3 (88089678144619) true = box12112_6_gram402_right := by decide +kernel

private def box12112_6_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram402_left.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b1729162653251322130))).map Grid.toRows)
private def box12112_6_gram403_run0 : Option (Grid 12) := box12112_6_gram403_run0Rows.map Grid.ofRows
private theorem box12112_6_gram403_run0_eq : (box12112_6_gram402_left.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b1729162653251322130)) = box12112_6_gram403_run0 := by decide +kernel

private theorem box12112_6_gram403_run : box12112_6_gram402_left.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b1729162653251322130) = box12112_6_gram403_run0 :=
  box12112_6_gram403_run0_eq

def box12112_6_gram403 : Tree 12 := .close 15 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b1729162653251322130
private theorem box12112_6_gram403_checked : box12112_6_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram402_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram403_run (by decide +kernel)

private def box12112_6_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram402_right.bind (run row12112Orientation.signs 32 0xb241b42142104096b1a5b563b2635182b372b17290626532b432643281325132603243919071213042103210a194728391837183b26370634253b37293628132603292712130))).map Grid.toRows)
private def box12112_6_gram404_run0 : Option (Grid 12) := box12112_6_gram404_run0Rows.map Grid.ofRows
private theorem box12112_6_gram404_run0_eq : (box12112_6_gram402_right.bind (run row12112Orientation.signs 32 0xb241b42142104096b1a5b563b2635182b372b17290626532b432643281325132603243919071213042103210a194728391837183b26370634253b37293628132603292712130)) = box12112_6_gram404_run0 := by decide +kernel

private def box12112_6_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram404_run0.bind (run row12112Orientation.signs 3 0xb241b4214210))).map Grid.toRows)
private def box12112_6_gram404_run32 : Option (Grid 12) := box12112_6_gram404_run32Rows.map Grid.ofRows
private theorem box12112_6_gram404_run32_eq : (box12112_6_gram404_run0.bind (run row12112Orientation.signs 3 0xb241b4214210)) = box12112_6_gram404_run32 := by decide +kernel

private theorem box12112_6_gram404_run : box12112_6_gram402_right.bind (run row12112Orientation.signs 35 0xb241b42142104096b1a5b563b2635182b372b17290626532b432643281325132603243919071213042103210a194728391837183b26370634253b37293628132603292712130) = box12112_6_gram404_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb241b42142104096b1a5b563b2635182b372b17290626532b432643281325132603243919071213042103210a194728391837183b26370634253b37293628132603292712130 box12112_6_gram404_run0_eq (box12112_6_gram404_run32_eq)

def box12112_6_gram404 : Tree 12 := .close 35 0xb241b42142104096b1a5b563b2635182b372b17290626532b432643281325132603243919071213042103210a194728391837183b26370634253b37293628132603292712130
private theorem box12112_6_gram404_checked : box12112_6_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram402_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram404_run (by decide +kernel)

def box12112_6_gram402 : Tree 12 := .split 2 0xb263b372 2 3 (88089678144619) box12112_6_gram403 box12112_6_gram404
private theorem box12112_6_gram402_checked : box12112_6_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram400_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram402_run box12112_6_gram402_left_eq box12112_6_gram402_right_eq box12112_6_gram403_checked box12112_6_gram404_checked

def box12112_6_gram400 : Tree 12 := .split 13 0xb263b37240317683b263b372439193629271b263916261326032 2 8 (-121602877446936) box12112_6_gram401 box12112_6_gram402
private theorem box12112_6_gram400_checked : box12112_6_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram399_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram400_run box12112_6_gram400_left_eq box12112_6_gram400_right_eq box12112_6_gram401_checked box12112_6_gram402_checked

private def box12112_6_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram399_right.bind (run row12112Orientation.signs 25 0xb263b3724296b263b37264804210b263b37240318690b26343919071706393629271a1947683867391629062653261326032))).map Grid.toRows)
private def box12112_6_gram405_run0 : Option (Grid 12) := box12112_6_gram405_run0Rows.map Grid.ofRows
private theorem box12112_6_gram405_run0_eq : (box12112_6_gram399_right.bind (run row12112Orientation.signs 25 0xb263b3724296b263b37264804210b263b37240318690b26343919071706393629271a1947683867391629062653261326032)) = box12112_6_gram405_run0 := by decide +kernel

private theorem box12112_6_gram405_run : box12112_6_gram399_right.bind (run row12112Orientation.signs 25 0xb263b3724296b263b37264804210b263b37240318690b26343919071706393629271a1947683867391629062653261326032) = box12112_6_gram405_run0 :=
  box12112_6_gram405_run0_eq

private def box12112_6_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram405_run0 0 0 2 8 (-121602877446936) false).map Grid.toRows)
private def box12112_6_gram405_left : Option (Grid 12) := box12112_6_gram405_leftRows.map Grid.ofRows
private theorem box12112_6_gram405_left_eq : splitChild? row12112Orientation.signs box12112_6_gram405_run0 0 0 2 8 (-121602877446936) false = box12112_6_gram405_left := by decide +kernel

private def box12112_6_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram405_run0 0 0 2 8 (-121602877446936) true).map Grid.toRows)
private def box12112_6_gram405_right : Option (Grid 12) := box12112_6_gram405_rightRows.map Grid.ofRows
private theorem box12112_6_gram405_right_eq : splitChild? row12112Orientation.signs box12112_6_gram405_run0 0 0 2 8 (-121602877446936) true = box12112_6_gram405_right := by decide +kernel

private def box12112_6_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram405_left.bind (run row12112Orientation.signs 32 0x91749164645374b2b432743242b1435142517431432174ba54ba4296b1a4b263b453b172b4324321643054bab563b372b43243917285b263b372917293629271a7217521a285728572837183b2635182b372813275217280))).map Grid.toRows)
private def box12112_6_gram406_run0 : Option (Grid 12) := box12112_6_gram406_run0Rows.map Grid.ofRows
private theorem box12112_6_gram406_run0_eq : (box12112_6_gram405_left.bind (run row12112Orientation.signs 32 0x91749164645374b2b432743242b1435142517431432174ba54ba4296b1a4b263b453b172b4324321643054bab563b372b43243917285b263b372917293629271a7217521a285728572837183b2635182b372813275217280)) = box12112_6_gram406_run0 := by decide +kernel

private def box12112_6_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram406_run0.bind (run row12112Orientation.signs 12 0x91749164645374b2b432743242b1435142517431432174ba))).map Grid.toRows)
private def box12112_6_gram406_run32 : Option (Grid 12) := box12112_6_gram406_run32Rows.map Grid.ofRows
private theorem box12112_6_gram406_run32_eq : (box12112_6_gram406_run0.bind (run row12112Orientation.signs 12 0x91749164645374b2b432743242b1435142517431432174ba)) = box12112_6_gram406_run32 := by decide +kernel

private theorem box12112_6_gram406_run : box12112_6_gram405_left.bind (run row12112Orientation.signs 44 0x91749164645374b2b432743242b1435142517431432174ba54ba4296b1a4b263b453b172b4324321643054bab563b372b43243917285b263b372917293629271a7217521a285728572837183b2635182b372813275217280) = box12112_6_gram406_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x91749164645374b2b432743242b1435142517431432174ba54ba4296b1a4b263b453b172b4324321643054bab563b372b43243917285b263b372917293629271a7217521a285728572837183b2635182b372813275217280 box12112_6_gram406_run0_eq (box12112_6_gram406_run32_eq)

def box12112_6_gram406 : Tree 12 := .close 44 0x91749164645374b2b432743242b1435142517431432174ba54ba4296b1a4b263b453b172b4324321643054bab563b372b43243917285b263b372917293629271a7217521a285728572837183b2635182b372813275217280
private theorem box12112_6_gram406_checked : box12112_6_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram405_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram406_run (by decide +kernel)

private def box12112_6_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram405_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285))).map Grid.toRows)
private def box12112_6_gram407_run0 : Option (Grid 12) := box12112_6_gram407_run0Rows.map Grid.ofRows
private theorem box12112_6_gram407_run0_eq : (box12112_6_gram405_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285)) = box12112_6_gram407_run0 := by decide +kernel

private theorem box12112_6_gram407_run : box12112_6_gram405_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285) = box12112_6_gram407_run0 :=
  box12112_6_gram407_run0_eq

private def box12112_6_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram407_run0 0 0 2 3 (88089678144619) false).map Grid.toRows)
private def box12112_6_gram407_left : Option (Grid 12) := box12112_6_gram407_leftRows.map Grid.ofRows
private theorem box12112_6_gram407_left_eq : splitChild? row12112Orientation.signs box12112_6_gram407_run0 0 0 2 3 (88089678144619) false = box12112_6_gram407_left := by decide +kernel

private def box12112_6_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram407_run0 0 0 2 3 (88089678144619) true).map Grid.toRows)
private def box12112_6_gram407_right : Option (Grid 12) := box12112_6_gram407_rightRows.map Grid.ofRows
private theorem box12112_6_gram407_right_eq : splitChild? row12112Orientation.signs box12112_6_gram407_run0 0 0 2 3 (88089678144619) true = box12112_6_gram407_right := by decide +kernel

private def box12112_6_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram407_left.bind (run row12112Orientation.signs 22 0x634242b1b461b451645143514251b52154ba51bab1a5b563b263b372b1726532b43271326132513243212130))).map Grid.toRows)
private def box12112_6_gram408_run0 : Option (Grid 12) := box12112_6_gram408_run0Rows.map Grid.ofRows
private theorem box12112_6_gram408_run0_eq : (box12112_6_gram407_left.bind (run row12112Orientation.signs 22 0x634242b1b461b451645143514251b52154ba51bab1a5b563b263b372b1726532b43271326132513243212130)) = box12112_6_gram408_run0 := by decide +kernel

private theorem box12112_6_gram408_run : box12112_6_gram407_left.bind (run row12112Orientation.signs 22 0x634242b1b461b451645143514251b52154ba51bab1a5b563b263b372b1726532b43271326132513243212130) = box12112_6_gram408_run0 :=
  box12112_6_gram408_run0_eq

def box12112_6_gram408 : Tree 12 := .close 22 0x634242b1b461b451645143514251b52154ba51bab1a5b563b263b372b1726532b43271326132513243212130
private theorem box12112_6_gram408_checked : box12112_6_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram407_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram408_run (by decide +kernel)

private def box12112_6_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram407_right.bind (run row12112Orientation.signs 8 0x6194645154bab563b432613243212130))).map Grid.toRows)
private def box12112_6_gram409_run0 : Option (Grid 12) := box12112_6_gram409_run0Rows.map Grid.ofRows
private theorem box12112_6_gram409_run0_eq : (box12112_6_gram407_right.bind (run row12112Orientation.signs 8 0x6194645154bab563b432613243212130)) = box12112_6_gram409_run0 := by decide +kernel

private theorem box12112_6_gram409_run : box12112_6_gram407_right.bind (run row12112Orientation.signs 8 0x6194645154bab563b432613243212130) = box12112_6_gram409_run0 :=
  box12112_6_gram409_run0_eq

def box12112_6_gram409 : Tree 12 := .close 8 0x6194645154bab563b432613243212130
private theorem box12112_6_gram409_checked : box12112_6_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram407_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram409_run (by decide +kernel)

def box12112_6_gram407 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285 2 3 (88089678144619) box12112_6_gram408 box12112_6_gram409
private theorem box12112_6_gram407_checked : box12112_6_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram405_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram407_run box12112_6_gram407_left_eq box12112_6_gram407_right_eq box12112_6_gram408_checked box12112_6_gram409_checked

def box12112_6_gram405 : Tree 12 := .split 25 0xb263b3724296b263b37264804210b263b37240318690b26343919071706393629271a1947683867391629062653261326032 2 8 (-121602877446936) box12112_6_gram406 box12112_6_gram407
private theorem box12112_6_gram405_checked : box12112_6_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram399_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram405_run box12112_6_gram405_left_eq box12112_6_gram405_right_eq box12112_6_gram406_checked box12112_6_gram407_checked

def box12112_6_gram399 : Tree 12 := .split 1 0x7285 3 6 (72239506832321) box12112_6_gram400 box12112_6_gram405
private theorem box12112_6_gram399_checked : box12112_6_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram397_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram399_run box12112_6_gram399_left_eq box12112_6_gram399_right_eq box12112_6_gram400_checked box12112_6_gram405_checked

def box12112_6_gram397 : Tree 12 := .split 2 0xb120b063 2 8 (-132251167909161) box12112_6_gram398 box12112_6_gram399
private theorem box12112_6_gram397_checked : box12112_6_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram396_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram397_run box12112_6_gram397_left_eq box12112_6_gram397_right_eq box12112_6_gram398_checked box12112_6_gram399_checked

private def box12112_6_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram396_right.bind (run row12112Orientation.signs 5 0xb120a194b06391626132))).map Grid.toRows)
private def box12112_6_gram410_run0 : Option (Grid 12) := box12112_6_gram410_run0Rows.map Grid.ofRows
private theorem box12112_6_gram410_run0_eq : (box12112_6_gram396_right.bind (run row12112Orientation.signs 5 0xb120a194b06391626132)) = box12112_6_gram410_run0 := by decide +kernel

private theorem box12112_6_gram410_run : box12112_6_gram396_right.bind (run row12112Orientation.signs 5 0xb120a194b06391626132) = box12112_6_gram410_run0 :=
  box12112_6_gram410_run0_eq

private def box12112_6_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram410_run0 0 0 2 8 (-132251167909161) false).map Grid.toRows)
private def box12112_6_gram410_left : Option (Grid 12) := box12112_6_gram410_leftRows.map Grid.ofRows
private theorem box12112_6_gram410_left_eq : splitChild? row12112Orientation.signs box12112_6_gram410_run0 0 0 2 8 (-132251167909161) false = box12112_6_gram410_left := by decide +kernel

private def box12112_6_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram410_run0 0 0 2 8 (-132251167909161) true).map Grid.toRows)
private def box12112_6_gram410_right : Option (Grid 12) := box12112_6_gram410_rightRows.map Grid.ofRows
private theorem box12112_6_gram410_right_eq : splitChild? row12112Orientation.signs box12112_6_gram410_run0 0 0 2 8 (-132251167909161) true = box12112_6_gram410_right := by decide +kernel

private def box12112_6_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram410_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_6_gram411_run0 : Option (Grid 12) := box12112_6_gram411_run0Rows.map Grid.ofRows
private theorem box12112_6_gram411_run0_eq : (box12112_6_gram410_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_6_gram411_run0 := by decide +kernel

private theorem box12112_6_gram411_run : box12112_6_gram410_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_6_gram411_run0 :=
  box12112_6_gram411_run0_eq

def box12112_6_gram411 : Tree 12 := .close 1 0x8032
private theorem box12112_6_gram411_checked : box12112_6_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram410_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram411_run (by decide +kernel)

private def box12112_6_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram410_right.bind (run row12112Orientation.signs 4 0xb263b3727285b263))).map Grid.toRows)
private def box12112_6_gram412_run0 : Option (Grid 12) := box12112_6_gram412_run0Rows.map Grid.ofRows
private theorem box12112_6_gram412_run0_eq : (box12112_6_gram410_right.bind (run row12112Orientation.signs 4 0xb263b3727285b263)) = box12112_6_gram412_run0 := by decide +kernel

private theorem box12112_6_gram412_run : box12112_6_gram410_right.bind (run row12112Orientation.signs 4 0xb263b3727285b263) = box12112_6_gram412_run0 :=
  box12112_6_gram412_run0_eq

private def box12112_6_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram412_run0 0 0 3 6 (96392489010586) false).map Grid.toRows)
private def box12112_6_gram412_left : Option (Grid 12) := box12112_6_gram412_leftRows.map Grid.ofRows
private theorem box12112_6_gram412_left_eq : splitChild? row12112Orientation.signs box12112_6_gram412_run0 0 0 3 6 (96392489010586) false = box12112_6_gram412_left := by decide +kernel

private def box12112_6_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram412_run0 0 0 3 6 (96392489010586) true).map Grid.toRows)
private def box12112_6_gram412_right : Option (Grid 12) := box12112_6_gram412_rightRows.map Grid.ofRows
private theorem box12112_6_gram412_right_eq : splitChild? row12112Orientation.signs box12112_6_gram412_run0 0 0 3 6 (96392489010586) true = box12112_6_gram412_right := by decide +kernel

private def box12112_6_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram412_left.bind (run row12112Orientation.signs 18 0x4031421043914031b26372637063b372b362936243919271768393629162653261326032))).map Grid.toRows)
private def box12112_6_gram413_run0 : Option (Grid 12) := box12112_6_gram413_run0Rows.map Grid.ofRows
private theorem box12112_6_gram413_run0_eq : (box12112_6_gram412_left.bind (run row12112Orientation.signs 18 0x4031421043914031b26372637063b372b362936243919271768393629162653261326032)) = box12112_6_gram413_run0 := by decide +kernel

private theorem box12112_6_gram413_run : box12112_6_gram412_left.bind (run row12112Orientation.signs 18 0x4031421043914031b26372637063b372b362936243919271768393629162653261326032) = box12112_6_gram413_run0 :=
  box12112_6_gram413_run0_eq

private def box12112_6_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram413_run0 0 0 2 8 (-121602877446936) false).map Grid.toRows)
private def box12112_6_gram413_left : Option (Grid 12) := box12112_6_gram413_leftRows.map Grid.ofRows
private theorem box12112_6_gram413_left_eq : splitChild? row12112Orientation.signs box12112_6_gram413_run0 0 0 2 8 (-121602877446936) false = box12112_6_gram413_left := by decide +kernel

private def box12112_6_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram413_run0 0 0 2 8 (-121602877446936) true).map Grid.toRows)
private def box12112_6_gram413_right : Option (Grid 12) := box12112_6_gram413_rightRows.map Grid.ofRows
private theorem box12112_6_gram413_right_eq : splitChild? row12112Orientation.signs box12112_6_gram413_run0 0 0 2 8 (-121602877446936) true = box12112_6_gram413_right := by decide +kernel

private def box12112_6_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram413_left.bind (run row12112Orientation.signs 32 0x91749164645374b2b43242b174214321423074ba54ba4296b1947483b26384536453b982b872b372b172b962b43240314321421054ba4296b563b263b372b362b43243914031643042104296b263b372b36293624391927140316430b263b3729172b362936243919271a721a285728572837183b873b263b37293628132927175217280))).map Grid.toRows)
private def box12112_6_gram414_run0 : Option (Grid 12) := box12112_6_gram414_run0Rows.map Grid.ofRows
private theorem box12112_6_gram414_run0_eq : (box12112_6_gram413_left.bind (run row12112Orientation.signs 32 0x91749164645374b2b43242b174214321423074ba54ba4296b1947483b26384536453b982b872b372b172b962b43240314321421054ba4296b563b263b372b362b43243914031643042104296b263b372b36293624391927140316430b263b3729172b362936243919271a721a285728572837183b873b263b37293628132927175217280)) = box12112_6_gram414_run0 := by decide +kernel

private def box12112_6_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram414_run0.bind (run row12112Orientation.signs 32 0x91749164645374b2b43242b174214321423074ba54ba4296b1947483b26384536453b982b872b372b172b962b43240314321421054ba4296b563b263b372b362b4324391))).map Grid.toRows)
private def box12112_6_gram414_run32 : Option (Grid 12) := box12112_6_gram414_run32Rows.map Grid.ofRows
private theorem box12112_6_gram414_run32_eq : (box12112_6_gram414_run0.bind (run row12112Orientation.signs 32 0x91749164645374b2b43242b174214321423074ba54ba4296b1947483b26384536453b982b872b372b172b962b43240314321421054ba4296b563b263b372b362b4324391)) = box12112_6_gram414_run32 := by decide +kernel

private def box12112_6_gram414_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram414_run32.bind (run row12112Orientation.signs 2 0x91749164))).map Grid.toRows)
private def box12112_6_gram414_run64 : Option (Grid 12) := box12112_6_gram414_run64Rows.map Grid.ofRows
private theorem box12112_6_gram414_run64_eq : (box12112_6_gram414_run32.bind (run row12112Orientation.signs 2 0x91749164)) = box12112_6_gram414_run64 := by decide +kernel

private theorem box12112_6_gram414_run : box12112_6_gram413_left.bind (run row12112Orientation.signs 66 0x91749164645374b2b43242b174214321423074ba54ba4296b1947483b26384536453b982b872b372b172b962b43240314321421054ba4296b563b263b372b362b43243914031643042104296b263b372b36293624391927140316430b263b3729172b362936243919271a721a285728572837183b873b263b37293628132927175217280) = box12112_6_gram414_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0x91749164645374b2b43242b174214321423074ba54ba4296b1947483b26384536453b982b872b372b172b962b43240314321421054ba4296b563b263b372b362b43243914031643042104296b263b372b36293624391927140316430b263b3729172b362936243919271a721a285728572837183b873b263b37293628132927175217280 box12112_6_gram414_run0_eq (run_from_eq row12112Orientation.signs 32 2 0x91749164645374b2b43242b174214321423074ba54ba4296b1947483b26384536453b982b872b372b172b962b43240314321421054ba4296b563b263b372b362b4324391 box12112_6_gram414_run32_eq (box12112_6_gram414_run64_eq))

def box12112_6_gram414 : Tree 12 := .close 66 0x91749164645374b2b43242b174214321423074ba54ba4296b1947483b26384536453b982b872b372b172b962b43240314321421054ba4296b563b263b372b362b43243914031643042104296b263b372b36293624391927140316430b263b3729172b362936243919271a721a285728572837183b873b263b37293628132927175217280
private theorem box12112_6_gram414_checked : box12112_6_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram413_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram414_run (by decide +kernel)

private def box12112_6_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram413_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b362b263b3727285))).map Grid.toRows)
private def box12112_6_gram415_run0 : Option (Grid 12) := box12112_6_gram415_run0Rows.map Grid.ofRows
private theorem box12112_6_gram415_run0_eq : (box12112_6_gram413_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b362b263b3727285)) = box12112_6_gram415_run0 := by decide +kernel

private theorem box12112_6_gram415_run : box12112_6_gram413_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b362b263b3727285) = box12112_6_gram415_run0 :=
  box12112_6_gram415_run0_eq

private def box12112_6_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram415_run0 0 0 2 3 (88089678144619) false).map Grid.toRows)
private def box12112_6_gram415_left : Option (Grid 12) := box12112_6_gram415_leftRows.map Grid.ofRows
private theorem box12112_6_gram415_left_eq : splitChild? row12112Orientation.signs box12112_6_gram415_run0 0 0 2 3 (88089678144619) false = box12112_6_gram415_left := by decide +kernel

private def box12112_6_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram415_run0 0 0 2 3 (88089678144619) true).map Grid.toRows)
private def box12112_6_gram415_right : Option (Grid 12) := box12112_6_gram415_rightRows.map Grid.ofRows
private theorem box12112_6_gram415_right_eq : splitChild? row12112Orientation.signs box12112_6_gram415_run0 0 0 2 3 (88089678144619) true = box12112_6_gram415_right := by decide +kernel

private def box12112_6_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram415_left.bind (run row12112Orientation.signs 19 0x4362643242b14351425154ba51bab1a5b563b263b372b172b3626532b4327132513243212130))).map Grid.toRows)
private def box12112_6_gram416_run0 : Option (Grid 12) := box12112_6_gram416_run0Rows.map Grid.ofRows
private theorem box12112_6_gram416_run0_eq : (box12112_6_gram415_left.bind (run row12112Orientation.signs 19 0x4362643242b14351425154ba51bab1a5b563b263b372b172b3626532b4327132513243212130)) = box12112_6_gram416_run0 := by decide +kernel

private theorem box12112_6_gram416_run : box12112_6_gram415_left.bind (run row12112Orientation.signs 19 0x4362643242b14351425154ba51bab1a5b563b263b372b172b3626532b4327132513243212130) = box12112_6_gram416_run0 :=
  box12112_6_gram416_run0_eq

def box12112_6_gram416 : Tree 12 := .close 19 0x4362643242b14351425154ba51bab1a5b563b263b372b172b3626532b4327132513243212130
private theorem box12112_6_gram416_checked : box12112_6_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram415_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram416_run (by decide +kernel)

private def box12112_6_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram415_right.bind (run row12112Orientation.signs 30 0xb194b453b982b582b872b372b172b9629271546143512130321054ba728572837183b873b5637563b263b36291626532b43281326132513243212130))).map Grid.toRows)
private def box12112_6_gram417_run0 : Option (Grid 12) := box12112_6_gram417_run0Rows.map Grid.ofRows
private theorem box12112_6_gram417_run0_eq : (box12112_6_gram415_right.bind (run row12112Orientation.signs 30 0xb194b453b982b582b872b372b172b9629271546143512130321054ba728572837183b873b5637563b263b36291626532b43281326132513243212130)) = box12112_6_gram417_run0 := by decide +kernel

private theorem box12112_6_gram417_run : box12112_6_gram415_right.bind (run row12112Orientation.signs 30 0xb194b453b982b582b872b372b172b9629271546143512130321054ba728572837183b873b5637563b263b36291626532b43281326132513243212130) = box12112_6_gram417_run0 :=
  box12112_6_gram417_run0_eq

def box12112_6_gram417 : Tree 12 := .close 30 0xb194b453b982b582b872b372b172b9629271546143512130321054ba728572837183b873b5637563b263b36291626532b43281326132513243212130
private theorem box12112_6_gram417_checked : box12112_6_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram415_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram417_run (by decide +kernel)

def box12112_6_gram415 : Tree 12 := .split 8 0xb263b372b263b372b362b263b3727285 2 3 (88089678144619) box12112_6_gram416 box12112_6_gram417
private theorem box12112_6_gram415_checked : box12112_6_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram413_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram415_run box12112_6_gram415_left_eq box12112_6_gram415_right_eq box12112_6_gram416_checked box12112_6_gram417_checked

def box12112_6_gram413 : Tree 12 := .split 18 0x4031421043914031b26372637063b372b362936243919271768393629162653261326032 2 8 (-121602877446936) box12112_6_gram414 box12112_6_gram415
private theorem box12112_6_gram413_checked : box12112_6_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram412_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram413_run box12112_6_gram413_left_eq box12112_6_gram413_right_eq box12112_6_gram414_checked box12112_6_gram415_checked

private def box12112_6_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram412_right.bind (run row12112Orientation.signs 32 0xb1a4b453b372b362a152b432a2b14321421054bab1a4a1524391b480a2b893b6a8b5b873b563b263b0638453b982b372b172b962b36243914031b873b263b372b36293624391927172857563b2637263b372b362936292717683b263b372b3629162b062653261326032))).map Grid.toRows)
private def box12112_6_gram418_run0 : Option (Grid 12) := box12112_6_gram418_run0Rows.map Grid.ofRows
private theorem box12112_6_gram418_run0_eq : (box12112_6_gram412_right.bind (run row12112Orientation.signs 32 0xb1a4b453b372b362a152b432a2b14321421054bab1a4a1524391b480a2b893b6a8b5b873b563b263b0638453b982b372b172b962b36243914031b873b263b372b36293624391927172857563b2637263b372b362936292717683b263b372b3629162b062653261326032)) = box12112_6_gram418_run0 := by decide +kernel

private def box12112_6_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram418_run0.bind (run row12112Orientation.signs 21 0xb1a4b453b372b362a152b432a2b14321421054bab1a4a1524391b480a2b893b6a8b5b873b563b263b063))).map Grid.toRows)
private def box12112_6_gram418_run32 : Option (Grid 12) := box12112_6_gram418_run32Rows.map Grid.ofRows
private theorem box12112_6_gram418_run32_eq : (box12112_6_gram418_run0.bind (run row12112Orientation.signs 21 0xb1a4b453b372b362a152b432a2b14321421054bab1a4a1524391b480a2b893b6a8b5b873b563b263b063)) = box12112_6_gram418_run32 := by decide +kernel

private theorem box12112_6_gram418_run : box12112_6_gram412_right.bind (run row12112Orientation.signs 53 0xb1a4b453b372b362a152b432a2b14321421054bab1a4a1524391b480a2b893b6a8b5b873b563b263b0638453b982b372b172b962b36243914031b873b263b372b36293624391927172857563b2637263b372b362936292717683b263b372b3629162b062653261326032) = box12112_6_gram418_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb1a4b453b372b362a152b432a2b14321421054bab1a4a1524391b480a2b893b6a8b5b873b563b263b0638453b982b372b172b962b36243914031b873b263b372b36293624391927172857563b2637263b372b362936292717683b263b372b3629162b062653261326032 box12112_6_gram418_run0_eq (box12112_6_gram418_run32_eq)

def box12112_6_gram418 : Tree 12 := .close 53 0xb1a4b453b372b362a152b432a2b14321421054bab1a4a1524391b480a2b893b6a8b5b873b563b263b0638453b982b372b172b962b36243914031b873b263b372b36293624391927172857563b2637263b372b362936292717683b263b372b3629162b062653261326032
private theorem box12112_6_gram418_checked : box12112_6_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram418_run (by decide +kernel)

def box12112_6_gram412 : Tree 12 := .split 4 0xb263b3727285b263 3 6 (96392489010586) box12112_6_gram413 box12112_6_gram418
private theorem box12112_6_gram412_checked : box12112_6_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram410_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram412_run box12112_6_gram412_left_eq box12112_6_gram412_right_eq box12112_6_gram413_checked box12112_6_gram418_checked

def box12112_6_gram410 : Tree 12 := .split 5 0xb120a194b06391626132 2 8 (-132251167909161) box12112_6_gram411 box12112_6_gram412
private theorem box12112_6_gram410_checked : box12112_6_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram396_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram410_run box12112_6_gram410_left_eq box12112_6_gram410_right_eq box12112_6_gram411_checked box12112_6_gram412_checked

def box12112_6_gram396 : Tree 12 := .split 8 0x91727521513292715120506365326032 3 6 (84315997921454) box12112_6_gram397 box12112_6_gram410
private theorem box12112_6_gram396_checked : box12112_6_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram374_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram396_run box12112_6_gram396_left_eq box12112_6_gram396_right_eq box12112_6_gram397_checked box12112_6_gram410_checked

def box12112_6_gram374 : Tree 12 := .split 20 0x72832130321021303210213032102130321021303210613021303210425365826032823172302130 3 6 (60163015743189) box12112_6_gram375 box12112_6_gram396
theorem box12112_6_gram374_checked : box12112_6_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram290_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram374_run box12112_6_gram374_left_eq box12112_6_gram374_right_eq box12112_6_gram375_checked box12112_6_gram396_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
