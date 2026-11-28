module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27739_4_start : Option (Grid 12) := box27739_4_startRows.map Grid.ofRows
private theorem box27739_4_start_eq : (some (angleStart row27739Pattern row27739Cuts (205265626766245, 205635062673177))) = box27739_4_start := by decide +kernel

private def box27739_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_4_start.bind (run row27739Orientation.signs 13 0x32107054502121507395a785a8b46152a0528571847182718541))).map Grid.toRows)
private def box27739_4_gram0_run0 : Option (Grid 12) := box27739_4_gram0_run0Rows.map Grid.ofRows
private theorem box27739_4_gram0_run0_eq : (box27739_4_start.bind (run row27739Orientation.signs 13 0x32107054502121507395a785a8b46152a0528571847182718541)) = box27739_4_gram0_run0 := by decide +kernel

private theorem box27739_4_gram0_run : box27739_4_start.bind (run row27739Orientation.signs 13 0x32107054502121507395a785a8b46152a0528571847182718541) = box27739_4_gram0_run0 :=
  box27739_4_gram0_run0_eq

private def box27739_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_4_gram0_run0 0 0 0 7 (101128741726382) false).map Grid.toRows)
private def box27739_4_gram0_left : Option (Grid 12) := box27739_4_gram0_leftRows.map Grid.ofRows
private theorem box27739_4_gram0_left_eq : splitChild? row27739Orientation.signs box27739_4_gram0_run0 0 0 0 7 (101128741726382) false = box27739_4_gram0_left := by decide +kernel

private def box27739_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_4_gram0_run0 0 0 0 7 (101128741726382) true).map Grid.toRows)
private def box27739_4_gram0_right : Option (Grid 12) := box27739_4_gram0_rightRows.map Grid.ofRows
private theorem box27739_4_gram0_right_eq : splitChild? row27739Orientation.signs box27739_4_gram0_run0 0 0 0 7 (101128741726382) true = box27739_4_gram0_right := by decide +kernel

private def box27739_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_4_gram0_left.bind (run row27739Orientation.signs 32 0xb062b642b28182714271b1802180b1708170b7408130b29660a5b695926580b4b0a46094b184b084a08465a364a3b5936593b193b283925390538271807142517051405150219170a350b340a3402130531052103210a387a395b0a4b084437150714071705150213270a940213073103210b0a480a4a0845074705480734071705150214390213073105074705440713270974097307310))).map Grid.toRows)
private def box27739_4_gram1_run0 : Option (Grid 12) := box27739_4_gram1_run0Rows.map Grid.ofRows
private theorem box27739_4_gram1_run0_eq : (box27739_4_gram0_left.bind (run row27739Orientation.signs 32 0xb062b642b28182714271b1802180b1708170b7408130b29660a5b695926580b4b0a46094b184b084a08465a364a3b5936593b193b283925390538271807142517051405150219170a350b340a3402130531052103210a387a395b0a4b084437150714071705150213270a940213073103210b0a480a4a0845074705480734071705150214390213073105074705440713270974097307310)) = box27739_4_gram1_run0 := by decide +kernel

private def box27739_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_4_gram1_run0.bind (run row27739Orientation.signs 32 0xb062b642b28182714271b1802180b1708170b7408130b29660a5b695926580b4b0a46094b184b084a08465a364a3b5936593b193b283925390538271807142517051405150219170a350b340a3402130531052103210a387))).map Grid.toRows)
private def box27739_4_gram1_run32 : Option (Grid 12) := box27739_4_gram1_run32Rows.map Grid.ofRows
private theorem box27739_4_gram1_run32_eq : (box27739_4_gram1_run0.bind (run row27739Orientation.signs 32 0xb062b642b28182714271b1802180b1708170b7408130b29660a5b695926580b4b0a46094b184b084a08465a364a3b5936593b193b283925390538271807142517051405150219170a350b340a3402130531052103210a387)) = box27739_4_gram1_run32 := by decide +kernel

private def box27739_4_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_4_gram1_run32.bind (run row27739Orientation.signs 12 0xb062b642b28182714271b1802180b1708170b7408130b296))).map Grid.toRows)
private def box27739_4_gram1_run64 : Option (Grid 12) := box27739_4_gram1_run64Rows.map Grid.ofRows
private theorem box27739_4_gram1_run64_eq : (box27739_4_gram1_run32.bind (run row27739Orientation.signs 12 0xb062b642b28182714271b1802180b1708170b7408130b296)) = box27739_4_gram1_run64 := by decide +kernel

private theorem box27739_4_gram1_run : box27739_4_gram0_left.bind (run row27739Orientation.signs 76 0xb062b642b28182714271b1802180b1708170b7408130b29660a5b695926580b4b0a46094b184b084a08465a364a3b5936593b193b283925390538271807142517051405150219170a350b340a3402130531052103210a387a395b0a4b084437150714071705150213270a940213073103210b0a480a4a0845074705480734071705150214390213073105074705440713270974097307310) = box27739_4_gram1_run64 :=
  run_from_eq row27739Orientation.signs 32 44 0xb062b642b28182714271b1802180b1708170b7408130b29660a5b695926580b4b0a46094b184b084a08465a364a3b5936593b193b283925390538271807142517051405150219170a350b340a3402130531052103210a387a395b0a4b084437150714071705150213270a940213073103210b0a480a4a0845074705480734071705150214390213073105074705440713270974097307310 box27739_4_gram1_run0_eq (run_from_eq row27739Orientation.signs 32 12 0xb062b642b28182714271b1802180b1708170b7408130b29660a5b695926580b4b0a46094b184b084a08465a364a3b5936593b193b283925390538271807142517051405150219170a350b340a3402130531052103210a387 box27739_4_gram1_run32_eq (box27739_4_gram1_run64_eq))

def box27739_4_gram1 : Tree 12 := .close 76 0xb062b642b28182714271b1802180b1708170b7408130b29660a5b695926580b4b0a46094b184b084a08465a364a3b5936593b193b283925390538271807142517051405150219170a350b340a3402130531052103210a387a395b0a4b084437150714071705150213270a940213073103210b0a480a4a0845074705480734071705150214390213073105074705440713270974097307310
private theorem box27739_4_gram1_checked : box27739_4_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box27739_4_gram1_run (by decide +kernel)

private def box27739_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_4_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071))).map Grid.toRows)
private def box27739_4_gram2_run0 : Option (Grid 12) := box27739_4_gram2_run0Rows.map Grid.ofRows
private theorem box27739_4_gram2_run0_eq : (box27739_4_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071)) = box27739_4_gram2_run0 := by decide +kernel

private theorem box27739_4_gram2_run : box27739_4_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071) = box27739_4_gram2_run0 :=
  box27739_4_gram2_run0_eq

private def box27739_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_4_gram2_run0 0 0 0 7 (137058382551665) false).map Grid.toRows)
private def box27739_4_gram2_left : Option (Grid 12) := box27739_4_gram2_leftRows.map Grid.ofRows
private theorem box27739_4_gram2_left_eq : splitChild? row27739Orientation.signs box27739_4_gram2_run0 0 0 0 7 (137058382551665) false = box27739_4_gram2_left := by decide +kernel

private def box27739_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_4_gram2_run0 0 0 0 7 (137058382551665) true).map Grid.toRows)
private def box27739_4_gram2_right : Option (Grid 12) := box27739_4_gram2_rightRows.map Grid.ofRows
private theorem box27739_4_gram2_right_eq : splitChild? row27739Orientation.signs box27739_4_gram2_run0 0 0 0 7 (137058382551665) true = box27739_4_gram2_right := by decide +kernel

private theorem box27739_4_gram3_run : box27739_4_gram2_left.bind (run row27739Orientation.signs 0 0x0) = box27739_4_gram2_left :=
  run_from_zero row27739Orientation.signs 0 box27739_4_gram2_left

private def box27739_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_4_gram2_left 0 0 0 7 (119093562139023) false).map Grid.toRows)
private def box27739_4_gram3_left : Option (Grid 12) := box27739_4_gram3_leftRows.map Grid.ofRows
private theorem box27739_4_gram3_left_eq : splitChild? row27739Orientation.signs box27739_4_gram2_left 0 0 0 7 (119093562139023) false = box27739_4_gram3_left := by decide +kernel

private def box27739_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_4_gram2_left 0 0 0 7 (119093562139023) true).map Grid.toRows)
private def box27739_4_gram3_right : Option (Grid 12) := box27739_4_gram3_rightRows.map Grid.ofRows
private theorem box27739_4_gram3_right_eq : splitChild? row27739Orientation.signs box27739_4_gram2_left 0 0 0 7 (119093562139023) true = box27739_4_gram3_right := by decide +kernel

private def box27739_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_4_gram3_left.bind (run row27739Orientation.signs 32 0x5286857686a5a8b465a3763265328571847182715271534186217621827021704350a840a340813021308620a38780b4b0a4b084a0845074827361738073765360434371407132707310))).map Grid.toRows)
private def box27739_4_gram4_run0 : Option (Grid 12) := box27739_4_gram4_run0Rows.map Grid.ofRows
private theorem box27739_4_gram4_run0_eq : (box27739_4_gram3_left.bind (run row27739Orientation.signs 32 0x5286857686a5a8b465a3763265328571847182715271534186217621827021704350a840a340813021308620a38780b4b0a4b084a0845074827361738073765360434371407132707310)) = box27739_4_gram4_run0 := by decide +kernel

private def box27739_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_4_gram4_run0.bind (run row27739Orientation.signs 5 0x5286857686a5a8b465a3))).map Grid.toRows)
private def box27739_4_gram4_run32 : Option (Grid 12) := box27739_4_gram4_run32Rows.map Grid.ofRows
private theorem box27739_4_gram4_run32_eq : (box27739_4_gram4_run0.bind (run row27739Orientation.signs 5 0x5286857686a5a8b465a3)) = box27739_4_gram4_run32 := by decide +kernel

private theorem box27739_4_gram4_run : box27739_4_gram3_left.bind (run row27739Orientation.signs 37 0x5286857686a5a8b465a3763265328571847182715271534186217621827021704350a840a340813021308620a38780b4b0a4b084a0845074827361738073765360434371407132707310) = box27739_4_gram4_run32 :=
  run_from_eq row27739Orientation.signs 32 5 0x5286857686a5a8b465a3763265328571847182715271534186217621827021704350a840a340813021308620a38780b4b0a4b084a0845074827361738073765360434371407132707310 box27739_4_gram4_run0_eq (box27739_4_gram4_run32_eq)

def box27739_4_gram4 : Tree 12 := .close 37 0x5286857686a5a8b465a3763265328571847182715271534186217621827021704350a840a340813021308620a38780b4b0a4b084a0845074827361738073765360434371407132707310
private theorem box27739_4_gram4_checked : box27739_4_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box27739_4_gram4_run (by decide +kernel)

private def box27739_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_4_gram3_right.bind (run row27739Orientation.signs 32 0xa287a28686a582a5a785a875a8b465a3a763a263a352653286718271b490a3406197a387a296a395a785a8b4a0b4b0a4b08491742174a052b49042704250a9409740a296a0b4b0a4b084a084925390534071534140314350a9409540a084b083975390537632534140319540b384865376539053653243718071507132707310))).map Grid.toRows)
private def box27739_4_gram5_run0 : Option (Grid 12) := box27739_4_gram5_run0Rows.map Grid.ofRows
private theorem box27739_4_gram5_run0_eq : (box27739_4_gram3_right.bind (run row27739Orientation.signs 32 0xa287a28686a582a5a785a875a8b465a3a763a263a352653286718271b490a3406197a387a296a395a785a8b4a0b4b0a4b08491742174a052b49042704250a9409740a296a0b4b0a4b084a084925390534071534140314350a9409540a084b083975390537632534140319540b384865376539053653243718071507132707310)) = box27739_4_gram5_run0 := by decide +kernel

private def box27739_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_4_gram5_run0.bind (run row27739Orientation.signs 32 0xa287a28686a582a5a785a875a8b465a3a763a263a352653286718271b490a3406197a387a296a395a785a8b4a0b4b0a4b08491742174a052b49042704250a940))).map Grid.toRows)
private def box27739_4_gram5_run32 : Option (Grid 12) := box27739_4_gram5_run32Rows.map Grid.ofRows
private theorem box27739_4_gram5_run32_eq : (box27739_4_gram5_run0.bind (run row27739Orientation.signs 32 0xa287a28686a582a5a785a875a8b465a3a763a263a352653286718271b490a3406197a387a296a395a785a8b4a0b4b0a4b08491742174a052b49042704250a940)) = box27739_4_gram5_run32 := by decide +kernel

private theorem box27739_4_gram5_run : box27739_4_gram3_right.bind (run row27739Orientation.signs 64 0xa287a28686a582a5a785a875a8b465a3a763a263a352653286718271b490a3406197a387a296a395a785a8b4a0b4b0a4b08491742174a052b49042704250a9409740a296a0b4b0a4b084a084925390534071534140314350a9409540a084b083975390537632534140319540b384865376539053653243718071507132707310) = box27739_4_gram5_run32 :=
  run_from_eq row27739Orientation.signs 32 32 0xa287a28686a582a5a785a875a8b465a3a763a263a352653286718271b490a3406197a387a296a395a785a8b4a0b4b0a4b08491742174a052b49042704250a9409740a296a0b4b0a4b084a084925390534071534140314350a9409540a084b083975390537632534140319540b384865376539053653243718071507132707310 box27739_4_gram5_run0_eq (box27739_4_gram5_run32_eq)

def box27739_4_gram5 : Tree 12 := .close 64 0xa287a28686a582a5a785a875a8b465a3a763a263a352653286718271b490a3406197a387a296a395a785a8b4a0b4b0a4b08491742174a052b49042704250a9409740a296a0b4b0a4b084a084925390534071534140314350a9409540a084b083975390537632534140319540b384865376539053653243718071507132707310
private theorem box27739_4_gram5_checked : box27739_4_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box27739_4_gram5_run (by decide +kernel)

def box27739_4_gram3 : Tree 12 := .split 0 0x0 0 7 (119093562139023) box27739_4_gram4 box27739_4_gram5
private theorem box27739_4_gram3_checked : box27739_4_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27739_4_gram3_run box27739_4_gram3_left_eq box27739_4_gram3_right_eq box27739_4_gram4_checked box27739_4_gram5_checked

private def box27739_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_4_gram2_right.bind (run row27739Orientation.signs 13 0x65bab6a5b6956532b59032509540b084b0839053807150714071))).map Grid.toRows)
private def box27739_4_gram6_run0 : Option (Grid 12) := box27739_4_gram6_run0Rows.map Grid.ofRows
private theorem box27739_4_gram6_run0_eq : (box27739_4_gram2_right.bind (run row27739Orientation.signs 13 0x65bab6a5b6956532b59032509540b084b0839053807150714071)) = box27739_4_gram6_run0 := by decide +kernel

private theorem box27739_4_gram6_run : box27739_4_gram2_right.bind (run row27739Orientation.signs 13 0x65bab6a5b6956532b59032509540b084b0839053807150714071) = box27739_4_gram6_run0 :=
  box27739_4_gram6_run0_eq

def box27739_4_gram6 : Tree 12 := .close 13 0x65bab6a5b6956532b59032509540b084b0839053807150714071
private theorem box27739_4_gram6_checked : box27739_4_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27739_4_gram6_run (by decide +kernel)

def box27739_4_gram2 : Tree 12 := .split 3 0xb38443505071 0 7 (137058382551665) box27739_4_gram3 box27739_4_gram6
private theorem box27739_4_gram2_checked : box27739_4_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_4_gram2_run box27739_4_gram2_left_eq box27739_4_gram2_right_eq box27739_4_gram3_checked box27739_4_gram6_checked

def box27739_4_gram0 : Tree 12 := .split 13 0x32107054502121507395a785a8b46152a0528571847182718541 0 7 (101128741726382) box27739_4_gram1 box27739_4_gram2
private theorem box27739_4_gram0_checked : box27739_4_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_4_start = true :=
  Tree.checkToFrom_split_eq box27739_4_gram0_run box27739_4_gram0_left_eq box27739_4_gram0_right_eq box27739_4_gram1_checked box27739_4_gram2_checked

def box27739_4 : CoherenceTree 12 := .box box27739_4_gram0

theorem box27739_4_checked : box27739_4.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27739_4_gram0)
    box27739_4_start_eq box27739_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
