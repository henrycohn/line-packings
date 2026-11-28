module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27739_5_start : Option (Grid 12) := box27739_5_startRows.map Grid.ofRows
private theorem box27739_5_start_eq : (some (angleStart row27739Pattern row27739Cuts (205635062673177, 206004498580110))) = box27739_5_start := by decide +kernel

private def box27739_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_5_start.bind (run row27739Orientation.signs 13 0x32107054502121507395a785a8b486536152a052857184718541))).map Grid.toRows)
private def box27739_5_gram0_run0 : Option (Grid 12) := box27739_5_gram0_run0Rows.map Grid.ofRows
private theorem box27739_5_gram0_run0_eq : (box27739_5_start.bind (run row27739Orientation.signs 13 0x32107054502121507395a785a8b486536152a052857184718541)) = box27739_5_gram0_run0 := by decide +kernel

private theorem box27739_5_gram0_run : box27739_5_start.bind (run row27739Orientation.signs 13 0x32107054502121507395a785a8b486536152a052857184718541) = box27739_5_gram0_run0 :=
  box27739_5_gram0_run0_eq

private def box27739_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_5_gram0_run0 0 0 0 7 (100366559554932) false).map Grid.toRows)
private def box27739_5_gram0_left : Option (Grid 12) := box27739_5_gram0_leftRows.map Grid.ofRows
private theorem box27739_5_gram0_left_eq : splitChild? row27739Orientation.signs box27739_5_gram0_run0 0 0 0 7 (100366559554932) false = box27739_5_gram0_left := by decide +kernel

private def box27739_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_5_gram0_run0 0 0 0 7 (100366559554932) true).map Grid.toRows)
private def box27739_5_gram0_right : Option (Grid 12) := box27739_5_gram0_rightRows.map Grid.ofRows
private theorem box27739_5_gram0_right_eq : splitChild? row27739Orientation.signs box27739_5_gram0_run0 0 0 0 7 (100366559554932) true = box27739_5_gram0_right := by decide +kernel

private def box27739_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_5_gram0_left.bind (run row27739Orientation.signs 32 0x218686a561a5a8b4a18465a3819386526152857184718271862198b021809170a350a84098409740a34081305310619780b4b0a4b084a08465a3827180717051405150219170a350a3402130531052103210a387a395b0a4a084807343715071439032702130731032106597507470544071705150219740213050744071327097307310))).map Grid.toRows)
private def box27739_5_gram1_run0 : Option (Grid 12) := box27739_5_gram1_run0Rows.map Grid.ofRows
private theorem box27739_5_gram1_run0_eq : (box27739_5_gram0_left.bind (run row27739Orientation.signs 32 0x218686a561a5a8b4a18465a3819386526152857184718271862198b021809170a350a84098409740a34081305310619780b4b0a4b084a08465a3827180717051405150219170a350a3402130531052103210a387a395b0a4a084807343715071439032702130731032106597507470544071705150219740213050744071327097307310)) = box27739_5_gram1_run0 := by decide +kernel

private def box27739_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_5_gram1_run0.bind (run row27739Orientation.signs 32 0x218686a561a5a8b4a18465a3819386526152857184718271862198b021809170a350a84098409740a34081305310619780b4b0a4b084a08465a382718071705140515021))).map Grid.toRows)
private def box27739_5_gram1_run32 : Option (Grid 12) := box27739_5_gram1_run32Rows.map Grid.ofRows
private theorem box27739_5_gram1_run32_eq : (box27739_5_gram1_run0.bind (run row27739Orientation.signs 32 0x218686a561a5a8b4a18465a3819386526152857184718271862198b021809170a350a84098409740a34081305310619780b4b0a4b084a08465a382718071705140515021)) = box27739_5_gram1_run32 := by decide +kernel

private def box27739_5_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_5_gram1_run32.bind (run row27739Orientation.signs 2 0x218686a5))).map Grid.toRows)
private def box27739_5_gram1_run64 : Option (Grid 12) := box27739_5_gram1_run64Rows.map Grid.ofRows
private theorem box27739_5_gram1_run64_eq : (box27739_5_gram1_run32.bind (run row27739Orientation.signs 2 0x218686a5)) = box27739_5_gram1_run64 := by decide +kernel

private theorem box27739_5_gram1_run : box27739_5_gram0_left.bind (run row27739Orientation.signs 66 0x218686a561a5a8b4a18465a3819386526152857184718271862198b021809170a350a84098409740a34081305310619780b4b0a4b084a08465a3827180717051405150219170a350a3402130531052103210a387a395b0a4a084807343715071439032702130731032106597507470544071705150219740213050744071327097307310) = box27739_5_gram1_run64 :=
  run_from_eq row27739Orientation.signs 32 34 0x218686a561a5a8b4a18465a3819386526152857184718271862198b021809170a350a84098409740a34081305310619780b4b0a4b084a08465a3827180717051405150219170a350a3402130531052103210a387a395b0a4a084807343715071439032702130731032106597507470544071705150219740213050744071327097307310 box27739_5_gram1_run0_eq (run_from_eq row27739Orientation.signs 32 2 0x218686a561a5a8b4a18465a3819386526152857184718271862198b021809170a350a84098409740a34081305310619780b4b0a4b084a08465a382718071705140515021 box27739_5_gram1_run32_eq (box27739_5_gram1_run64_eq))

def box27739_5_gram1 : Tree 12 := .close 66 0x218686a561a5a8b4a18465a3819386526152857184718271862198b021809170a350a84098409740a34081305310619780b4b0a4b084a08465a3827180717051405150219170a350a3402130531052103210a387a395b0a4a084807343715071439032702130731032106597507470544071705150219740213050744071327097307310
private theorem box27739_5_gram1_checked : box27739_5_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box27739_5_gram1_run (by decide +kernel)

private def box27739_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_5_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071))).map Grid.toRows)
private def box27739_5_gram2_run0 : Option (Grid 12) := box27739_5_gram2_run0Rows.map Grid.ofRows
private theorem box27739_5_gram2_run0_eq : (box27739_5_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071)) = box27739_5_gram2_run0 := by decide +kernel

private theorem box27739_5_gram2_run : box27739_5_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071) = box27739_5_gram2_run0 :=
  box27739_5_gram2_run0_eq

private def box27739_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_5_gram2_run0 0 0 0 7 (136012725818098) false).map Grid.toRows)
private def box27739_5_gram2_left : Option (Grid 12) := box27739_5_gram2_leftRows.map Grid.ofRows
private theorem box27739_5_gram2_left_eq : splitChild? row27739Orientation.signs box27739_5_gram2_run0 0 0 0 7 (136012725818098) false = box27739_5_gram2_left := by decide +kernel

private def box27739_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_5_gram2_run0 0 0 0 7 (136012725818098) true).map Grid.toRows)
private def box27739_5_gram2_right : Option (Grid 12) := box27739_5_gram2_rightRows.map Grid.ofRows
private theorem box27739_5_gram2_right_eq : splitChild? row27739Orientation.signs box27739_5_gram2_run0 0 0 0 7 (136012725818098) true = box27739_5_gram2_right := by decide +kernel

private theorem box27739_5_gram3_run : box27739_5_gram2_left.bind (run row27739Orientation.signs 0 0x0) = box27739_5_gram2_left :=
  run_from_zero row27739Orientation.signs 0 box27739_5_gram2_left

private def box27739_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_5_gram2_left 0 0 0 7 (118189642686515) false).map Grid.toRows)
private def box27739_5_gram3_left : Option (Grid 12) := box27739_5_gram3_leftRows.map Grid.ofRows
private theorem box27739_5_gram3_left_eq : splitChild? row27739Orientation.signs box27739_5_gram2_left 0 0 0 7 (118189642686515) false = box27739_5_gram3_left := by decide +kernel

private def box27739_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_5_gram2_left 0 0 0 7 (118189642686515) true).map Grid.toRows)
private def box27739_5_gram3_right : Option (Grid 12) := box27739_5_gram3_rightRows.map Grid.ofRows
private theorem box27739_5_gram3_right_eq : splitChild? row27739Orientation.signs box27739_5_gram2_left 0 0 0 7 (118189642686515) true = box27739_5_gram3_right := by decide +kernel

private def box27739_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_5_gram3_left.bind (run row27739Orientation.signs 32 0x312032b8b296926565a3b683b67386739253864276328271527142715341762121704350b7409540b340a340a31086baa387b0a4b084a08450746493b0832173807376534253b64361434371407132707310))).map Grid.toRows)
private def box27739_5_gram4_run0 : Option (Grid 12) := box27739_5_gram4_run0Rows.map Grid.ofRows
private theorem box27739_5_gram4_run0_eq : (box27739_5_gram3_left.bind (run row27739Orientation.signs 32 0x312032b8b296926565a3b683b67386739253864276328271527142715341762121704350b7409540b340a340a31086baa387b0a4b084a08450746493b0832173807376534253b64361434371407132707310)) = box27739_5_gram4_run0 := by decide +kernel

private def box27739_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_5_gram4_run0.bind (run row27739Orientation.signs 9 0x312032b8b296926565a3b683b67386739253))).map Grid.toRows)
private def box27739_5_gram4_run32 : Option (Grid 12) := box27739_5_gram4_run32Rows.map Grid.ofRows
private theorem box27739_5_gram4_run32_eq : (box27739_5_gram4_run0.bind (run row27739Orientation.signs 9 0x312032b8b296926565a3b683b67386739253)) = box27739_5_gram4_run32 := by decide +kernel

private theorem box27739_5_gram4_run : box27739_5_gram3_left.bind (run row27739Orientation.signs 41 0x312032b8b296926565a3b683b67386739253864276328271527142715341762121704350b7409540b340a340a31086baa387b0a4b084a08450746493b0832173807376534253b64361434371407132707310) = box27739_5_gram4_run32 :=
  run_from_eq row27739Orientation.signs 32 9 0x312032b8b296926565a3b683b67386739253864276328271527142715341762121704350b7409540b340a340a31086baa387b0a4b084a08450746493b0832173807376534253b64361434371407132707310 box27739_5_gram4_run0_eq (box27739_5_gram4_run32_eq)

def box27739_5_gram4 : Tree 12 := .close 41 0x312032b8b296926565a3b683b67386739253864276328271527142715341762121704350b7409540b340a340a31086baa387b0a4b084a08450746493b0832173807376534253b64361434371407132707310
private theorem box27739_5_gram4_checked : box27739_5_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27739_5_gram4_run (by decide +kernel)

private def box27739_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_5_gram3_right.bind (run row27739Orientation.signs 32 0x321021a882a7a2873287a1872187a29682a5a785a875a175a8b4a763a352b4908270a940a387a296a785a8b4b0a480a4b0849253a052b490a940a296a395a0b4b0a4a052a9409540a296a052a940a2969053a052a9409540a29692539053a9409540b084a08490535341403143509540b083905376325341403143509540b38476539053653243718071507132707310))).map Grid.toRows)
private def box27739_5_gram5_run0 : Option (Grid 12) := box27739_5_gram5_run0Rows.map Grid.ofRows
private theorem box27739_5_gram5_run0_eq : (box27739_5_gram3_right.bind (run row27739Orientation.signs 32 0x321021a882a7a2873287a1872187a29682a5a785a875a175a8b4a763a352b4908270a940a387a296a785a8b4b0a480a4b0849253a052b490a940a296a395a0b4b0a4a052a9409540a296a052a940a2969053a052a9409540a29692539053a9409540b084a08490535341403143509540b083905376325341403143509540b38476539053653243718071507132707310)) = box27739_5_gram5_run0 := by decide +kernel

private def box27739_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_5_gram5_run0.bind (run row27739Orientation.signs 32 0x321021a882a7a2873287a1872187a29682a5a785a875a175a8b4a763a352b4908270a940a387a296a785a8b4b0a480a4b0849253a052b490a940a296a395a0b4b0a4a052a9409540a296a052a940a296))).map Grid.toRows)
private def box27739_5_gram5_run32 : Option (Grid 12) := box27739_5_gram5_run32Rows.map Grid.ofRows
private theorem box27739_5_gram5_run32_eq : (box27739_5_gram5_run0.bind (run row27739Orientation.signs 32 0x321021a882a7a2873287a1872187a29682a5a785a875a175a8b4a763a352b4908270a940a387a296a785a8b4b0a480a4b0849253a052b490a940a296a395a0b4b0a4a052a9409540a296a052a940a296)) = box27739_5_gram5_run32 := by decide +kernel

private def box27739_5_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_5_gram5_run32.bind (run row27739Orientation.signs 8 0x321021a882a7a2873287a1872187a296))).map Grid.toRows)
private def box27739_5_gram5_run64 : Option (Grid 12) := box27739_5_gram5_run64Rows.map Grid.ofRows
private theorem box27739_5_gram5_run64_eq : (box27739_5_gram5_run32.bind (run row27739Orientation.signs 8 0x321021a882a7a2873287a1872187a296)) = box27739_5_gram5_run64 := by decide +kernel

private theorem box27739_5_gram5_run : box27739_5_gram3_right.bind (run row27739Orientation.signs 72 0x321021a882a7a2873287a1872187a29682a5a785a875a175a8b4a763a352b4908270a940a387a296a785a8b4b0a480a4b0849253a052b490a940a296a395a0b4b0a4a052a9409540a296a052a940a2969053a052a9409540a29692539053a9409540b084a08490535341403143509540b083905376325341403143509540b38476539053653243718071507132707310) = box27739_5_gram5_run64 :=
  run_from_eq row27739Orientation.signs 32 40 0x321021a882a7a2873287a1872187a29682a5a785a875a175a8b4a763a352b4908270a940a387a296a785a8b4b0a480a4b0849253a052b490a940a296a395a0b4b0a4a052a9409540a296a052a940a2969053a052a9409540a29692539053a9409540b084a08490535341403143509540b083905376325341403143509540b38476539053653243718071507132707310 box27739_5_gram5_run0_eq (run_from_eq row27739Orientation.signs 32 8 0x321021a882a7a2873287a1872187a29682a5a785a875a175a8b4a763a352b4908270a940a387a296a785a8b4b0a480a4b0849253a052b490a940a296a395a0b4b0a4a052a9409540a296a052a940a296 box27739_5_gram5_run32_eq (box27739_5_gram5_run64_eq))

def box27739_5_gram5 : Tree 12 := .close 72 0x321021a882a7a2873287a1872187a29682a5a785a875a175a8b4a763a352b4908270a940a387a296a785a8b4b0a480a4b0849253a052b490a940a296a395a0b4b0a4a052a9409540a296a052a940a2969053a052a9409540a29692539053a9409540b084a08490535341403143509540b083905376325341403143509540b38476539053653243718071507132707310
private theorem box27739_5_gram5_checked : box27739_5_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27739_5_gram5_run (by decide +kernel)

def box27739_5_gram3 : Tree 12 := .split 0 0x0 0 7 (118189642686515) box27739_5_gram4 box27739_5_gram5
private theorem box27739_5_gram3_checked : box27739_5_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27739_5_gram3_run box27739_5_gram3_left_eq box27739_5_gram3_right_eq box27739_5_gram4_checked box27739_5_gram5_checked

private def box27739_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_5_gram2_right.bind (run row27739Orientation.signs 20 0x65ba6587b6a586a5b695867276326532b5908270325095407310b0847054b0839053807150714071))).map Grid.toRows)
private def box27739_5_gram6_run0 : Option (Grid 12) := box27739_5_gram6_run0Rows.map Grid.ofRows
private theorem box27739_5_gram6_run0_eq : (box27739_5_gram2_right.bind (run row27739Orientation.signs 20 0x65ba6587b6a586a5b695867276326532b5908270325095407310b0847054b0839053807150714071)) = box27739_5_gram6_run0 := by decide +kernel

private theorem box27739_5_gram6_run : box27739_5_gram2_right.bind (run row27739Orientation.signs 20 0x65ba6587b6a586a5b695867276326532b5908270325095407310b0847054b0839053807150714071) = box27739_5_gram6_run0 :=
  box27739_5_gram6_run0_eq

def box27739_5_gram6 : Tree 12 := .close 20 0x65ba6587b6a586a5b695867276326532b5908270325095407310b0847054b0839053807150714071
private theorem box27739_5_gram6_checked : box27739_5_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box27739_5_gram6_run (by decide +kernel)

def box27739_5_gram2 : Tree 12 := .split 3 0xb38443505071 0 7 (136012725818098) box27739_5_gram3 box27739_5_gram6
private theorem box27739_5_gram2_checked : box27739_5_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_5_gram2_run box27739_5_gram2_left_eq box27739_5_gram2_right_eq box27739_5_gram3_checked box27739_5_gram6_checked

def box27739_5_gram0 : Tree 12 := .split 13 0x32107054502121507395a785a8b486536152a052857184718541 0 7 (100366559554932) box27739_5_gram1 box27739_5_gram2
private theorem box27739_5_gram0_checked : box27739_5_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_5_start = true :=
  Tree.checkToFrom_split_eq box27739_5_gram0_run box27739_5_gram0_left_eq box27739_5_gram0_right_eq box27739_5_gram1_checked box27739_5_gram2_checked

def box27739_5 : CoherenceTree 12 := .box box27739_5_gram0

theorem box27739_5_checked : box27739_5.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27739_5_gram0)
    box27739_5_start_eq box27739_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
