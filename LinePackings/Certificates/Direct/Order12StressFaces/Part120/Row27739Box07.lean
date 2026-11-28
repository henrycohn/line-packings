module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27739_7_start : Option (Grid 12) := box27739_7_startRows.map Grid.ofRows
private theorem box27739_7_start_eq : (some (angleStart row27739Pattern row27739Cuts (206373934487043, 206743370393976))) = box27739_7_start := by decide +kernel

private def box27739_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_7_start.bind (run row27739Orientation.signs 12 0xa18470545021215032107395a8b48653a052857184718541))).map Grid.toRows)
private def box27739_7_gram0_run0 : Option (Grid 12) := box27739_7_gram0_run0Rows.map Grid.ofRows
private theorem box27739_7_gram0_run0_eq : (box27739_7_start.bind (run row27739Orientation.signs 12 0xa18470545021215032107395a8b48653a052857184718541)) = box27739_7_gram0_run0 := by decide +kernel

private theorem box27739_7_gram0_run : box27739_7_start.bind (run row27739Orientation.signs 12 0xa18470545021215032107395a8b48653a052857184718541) = box27739_7_gram0_run0 :=
  box27739_7_gram0_run0_eq

private def box27739_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_7_gram0_run0 0 0 0 7 (98832651264804) false).map Grid.toRows)
private def box27739_7_gram0_left : Option (Grid 12) := box27739_7_gram0_leftRows.map Grid.ofRows
private theorem box27739_7_gram0_left_eq : splitChild? row27739Orientation.signs box27739_7_gram0_run0 0 0 0 7 (98832651264804) false = box27739_7_gram0_left := by decide +kernel

private def box27739_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_7_gram0_run0 0 0 0 7 (98832651264804) true).map Grid.toRows)
private def box27739_7_gram0_right : Option (Grid 12) := box27739_7_gram0_rightRows.map Grid.ofRows
private theorem box27739_7_gram0_right_eq : splitChild? row27739Orientation.signs box27739_7_gram0_run0 0 0 0 7 (98832651264804) true = box27739_7_gram0_right := by decide +kernel

private def box27739_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_7_gram0_left.bind (run row27739Orientation.signs 32 0x21b8b2a6a26565a38193b683a253865282718621b170a3509840b34021305310321086ba619761a5a384b18465a3659381939053b643b7814371827150213270b17091702170a350a8409840b740b140a3107310531080b4b0a4b084a0848071705140515021213052103210b083807350717051439032709740213073103210b39750744071705150213270213080a4507470544071327097307310))).map Grid.toRows)
private def box27739_7_gram1_run0 : Option (Grid 12) := box27739_7_gram1_run0Rows.map Grid.ofRows
private theorem box27739_7_gram1_run0_eq : (box27739_7_gram0_left.bind (run row27739Orientation.signs 32 0x21b8b2a6a26565a38193b683a253865282718621b170a3509840b34021305310321086ba619761a5a384b18465a3659381939053b643b7814371827150213270b17091702170a350a8409840b740b140a3107310531080b4b0a4b084a0848071705140515021213052103210b083807350717051439032709740213073103210b39750744071705150213270213080a4507470544071327097307310)) = box27739_7_gram1_run0 := by decide +kernel

private def box27739_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_7_gram1_run0.bind (run row27739Orientation.signs 32 0x21b8b2a6a26565a38193b683a253865282718621b170a3509840b34021305310321086ba619761a5a384b18465a3659381939053b643b7814371827150213270b17091702170a350a8409840b740b140a3107310531080b4b0a4b084))).map Grid.toRows)
private def box27739_7_gram1_run32 : Option (Grid 12) := box27739_7_gram1_run32Rows.map Grid.ofRows
private theorem box27739_7_gram1_run32_eq : (box27739_7_gram1_run0.bind (run row27739Orientation.signs 32 0x21b8b2a6a26565a38193b683a253865282718621b170a3509840b34021305310321086ba619761a5a384b18465a3659381939053b643b7814371827150213270b17091702170a350a8409840b740b140a3107310531080b4b0a4b084)) = box27739_7_gram1_run32 := by decide +kernel

private def box27739_7_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_7_gram1_run32.bind (run row27739Orientation.signs 14 0x21b8b2a6a26565a38193b683a253865282718621b170a3509840b340))).map Grid.toRows)
private def box27739_7_gram1_run64 : Option (Grid 12) := box27739_7_gram1_run64Rows.map Grid.ofRows
private theorem box27739_7_gram1_run64_eq : (box27739_7_gram1_run32.bind (run row27739Orientation.signs 14 0x21b8b2a6a26565a38193b683a253865282718621b170a3509840b340)) = box27739_7_gram1_run64 := by decide +kernel

private theorem box27739_7_gram1_run : box27739_7_gram0_left.bind (run row27739Orientation.signs 78 0x21b8b2a6a26565a38193b683a253865282718621b170a3509840b34021305310321086ba619761a5a384b18465a3659381939053b643b7814371827150213270b17091702170a350a8409840b740b140a3107310531080b4b0a4b084a0848071705140515021213052103210b083807350717051439032709740213073103210b39750744071705150213270213080a4507470544071327097307310) = box27739_7_gram1_run64 :=
  run_from_eq row27739Orientation.signs 32 46 0x21b8b2a6a26565a38193b683a253865282718621b170a3509840b34021305310321086ba619761a5a384b18465a3659381939053b643b7814371827150213270b17091702170a350a8409840b740b140a3107310531080b4b0a4b084a0848071705140515021213052103210b083807350717051439032709740213073103210b39750744071705150213270213080a4507470544071327097307310 box27739_7_gram1_run0_eq (run_from_eq row27739Orientation.signs 32 14 0x21b8b2a6a26565a38193b683a253865282718621b170a3509840b34021305310321086ba619761a5a384b18465a3659381939053b643b7814371827150213270b17091702170a350a8409840b740b140a3107310531080b4b0a4b084 box27739_7_gram1_run32_eq (box27739_7_gram1_run64_eq))

def box27739_7_gram1 : Tree 12 := .close 78 0x21b8b2a6a26565a38193b683a253865282718621b170a3509840b34021305310321086ba619761a5a384b18465a3659381939053b643b7814371827150213270b17091702170a350a8409840b740b140a3107310531080b4b0a4b084a0848071705140515021213052103210b083807350717051439032709740213073103210b39750744071705150213270213080a4507470544071327097307310
private theorem box27739_7_gram1_checked : box27739_7_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box27739_7_gram1_run (by decide +kernel)

private def box27739_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_7_gram0_right.bind (run row27739Orientation.signs 5 0xb3844350905380715071))).map Grid.toRows)
private def box27739_7_gram2_run0 : Option (Grid 12) := box27739_7_gram2_run0Rows.map Grid.ofRows
private theorem box27739_7_gram2_run0_eq : (box27739_7_gram0_right.bind (run row27739Orientation.signs 5 0xb3844350905380715071)) = box27739_7_gram2_run0 := by decide +kernel

private theorem box27739_7_gram2_run : box27739_7_gram0_right.bind (run row27739Orientation.signs 5 0xb3844350905380715071) = box27739_7_gram2_run0 :=
  box27739_7_gram2_run0_eq

private def box27739_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_7_gram2_run0 0 0 0 7 (133905222964485) false).map Grid.toRows)
private def box27739_7_gram2_left : Option (Grid 12) := box27739_7_gram2_leftRows.map Grid.ofRows
private theorem box27739_7_gram2_left_eq : splitChild? row27739Orientation.signs box27739_7_gram2_run0 0 0 0 7 (133905222964485) false = box27739_7_gram2_left := by decide +kernel

private def box27739_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_7_gram2_run0 0 0 0 7 (133905222964485) true).map Grid.toRows)
private def box27739_7_gram2_right : Option (Grid 12) := box27739_7_gram2_rightRows.map Grid.ofRows
private theorem box27739_7_gram2_right_eq : splitChild? row27739Orientation.signs box27739_7_gram2_run0 0 0 0 7 (133905222964485) true = box27739_7_gram2_right := by decide +kernel

private theorem box27739_7_gram3_run : box27739_7_gram2_left.bind (run row27739Orientation.signs 0 0x0) = box27739_7_gram2_left :=
  run_from_zero row27739Orientation.signs 0 box27739_7_gram2_left

private def box27739_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_7_gram2_left 0 0 0 7 (116368937114644) false).map Grid.toRows)
private def box27739_7_gram3_left : Option (Grid 12) := box27739_7_gram3_leftRows.map Grid.ofRows
private theorem box27739_7_gram3_left_eq : splitChild? row27739Orientation.signs box27739_7_gram2_left 0 0 0 7 (116368937114644) false = box27739_7_gram3_left := by decide +kernel

private def box27739_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_7_gram2_left 0 0 0 7 (116368937114644) true).map Grid.toRows)
private def box27739_7_gram3_right : Option (Grid 12) := box27739_7_gram3_rightRows.map Grid.ofRows
private theorem box27739_7_gram3_right_eq : splitChild? row27739Orientation.signs box27739_7_gram2_left 0 0 0 7 (116368937114644) true = box27739_7_gram3_right := by decide +kernel

private def box27739_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_7_gram3_left.bind (run row27739Orientation.signs 32 0x1083816381b280b2b1826352b15261526132827186ba65ba6197b2969265b284b184915465a3b5938193b68392538621325098409540b340a340531086ba65ba6197a38761a5b695a785917491549053763282715271427150715341b290927021704350b150a8409740b54095402130a310b0a4b084a0845074b08380737653425343714071327097307310))).map Grid.toRows)
private def box27739_7_gram4_run0 : Option (Grid 12) := box27739_7_gram4_run0Rows.map Grid.ofRows
private theorem box27739_7_gram4_run0_eq : (box27739_7_gram3_left.bind (run row27739Orientation.signs 32 0x1083816381b280b2b1826352b15261526132827186ba65ba6197b2969265b284b184915465a3b5938193b68392538621325098409540b340a340531086ba65ba6197a38761a5b695a785917491549053763282715271427150715341b290927021704350b150a8409740b54095402130a310b0a4b084a0845074b08380737653425343714071327097307310)) = box27739_7_gram4_run0 := by decide +kernel

private def box27739_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_7_gram4_run0.bind (run row27739Orientation.signs 32 0x1083816381b280b2b1826352b15261526132827186ba65ba6197b2969265b284b184915465a3b5938193b68392538621325098409540b340a340531086ba65ba6197a38761a5b695a7859174))).map Grid.toRows)
private def box27739_7_gram4_run32 : Option (Grid 12) := box27739_7_gram4_run32Rows.map Grid.ofRows
private theorem box27739_7_gram4_run32_eq : (box27739_7_gram4_run0.bind (run row27739Orientation.signs 32 0x1083816381b280b2b1826352b15261526132827186ba65ba6197b2969265b284b184915465a3b5938193b68392538621325098409540b340a340531086ba65ba6197a38761a5b695a7859174)) = box27739_7_gram4_run32 := by decide +kernel

private def box27739_7_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_7_gram4_run32.bind (run row27739Orientation.signs 6 0x1083816381b280b2b1826352))).map Grid.toRows)
private def box27739_7_gram4_run64 : Option (Grid 12) := box27739_7_gram4_run64Rows.map Grid.ofRows
private theorem box27739_7_gram4_run64_eq : (box27739_7_gram4_run32.bind (run row27739Orientation.signs 6 0x1083816381b280b2b1826352)) = box27739_7_gram4_run64 := by decide +kernel

private theorem box27739_7_gram4_run : box27739_7_gram3_left.bind (run row27739Orientation.signs 70 0x1083816381b280b2b1826352b15261526132827186ba65ba6197b2969265b284b184915465a3b5938193b68392538621325098409540b340a340531086ba65ba6197a38761a5b695a785917491549053763282715271427150715341b290927021704350b150a8409740b54095402130a310b0a4b084a0845074b08380737653425343714071327097307310) = box27739_7_gram4_run64 :=
  run_from_eq row27739Orientation.signs 32 38 0x1083816381b280b2b1826352b15261526132827186ba65ba6197b2969265b284b184915465a3b5938193b68392538621325098409540b340a340531086ba65ba6197a38761a5b695a785917491549053763282715271427150715341b290927021704350b150a8409740b54095402130a310b0a4b084a0845074b08380737653425343714071327097307310 box27739_7_gram4_run0_eq (run_from_eq row27739Orientation.signs 32 6 0x1083816381b280b2b1826352b15261526132827186ba65ba6197b2969265b284b184915465a3b5938193b68392538621325098409540b340a340531086ba65ba6197a38761a5b695a7859174 box27739_7_gram4_run32_eq (box27739_7_gram4_run64_eq))

def box27739_7_gram4 : Tree 12 := .close 70 0x1083816381b280b2b1826352b15261526132827186ba65ba6197b2969265b284b184915465a3b5938193b68392538621325098409540b340a340531086ba65ba6197a38761a5b695a785917491549053763282715271427150715341b290927021704350b150a8409740b54095402130a310b0a4b084a0845074b08380737653425343714071327097307310
private theorem box27739_7_gram4_checked : box27739_7_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27739_7_gram4_run (by decide +kernel)

private def box27739_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_7_gram3_right.bind (run row27739Orientation.signs 20 0xa9409540b695b59390539540534140314350b384a0846593b0839053534140314350437150717310))).map Grid.toRows)
private def box27739_7_gram5_run0 : Option (Grid 12) := box27739_7_gram5_run0Rows.map Grid.ofRows
private theorem box27739_7_gram5_run0_eq : (box27739_7_gram3_right.bind (run row27739Orientation.signs 20 0xa9409540b695b59390539540534140314350b384a0846593b0839053534140314350437150717310)) = box27739_7_gram5_run0 := by decide +kernel

private theorem box27739_7_gram5_run : box27739_7_gram3_right.bind (run row27739Orientation.signs 20 0xa9409540b695b59390539540534140314350b384a0846593b0839053534140314350437150717310) = box27739_7_gram5_run0 :=
  box27739_7_gram5_run0_eq

private def box27739_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_7_gram5_run0 0 0 0 7 (125137080039564) false).map Grid.toRows)
private def box27739_7_gram5_left : Option (Grid 12) := box27739_7_gram5_leftRows.map Grid.ofRows
private theorem box27739_7_gram5_left_eq : splitChild? row27739Orientation.signs box27739_7_gram5_run0 0 0 0 7 (125137080039564) false = box27739_7_gram5_left := by decide +kernel

private def box27739_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_7_gram5_run0 0 0 0 7 (125137080039564) true).map Grid.toRows)
private def box27739_7_gram5_right : Option (Grid 12) := box27739_7_gram5_rightRows.map Grid.ofRows
private theorem box27739_7_gram5_right_eq : splitChild? row27739Orientation.signs box27739_7_gram5_run0 0 0 0 7 (125137080039564) true = box27739_7_gram5_right := by decide +kernel

private def box27739_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_7_gram5_left.bind (run row27739Orientation.signs 26 0xa263a253a362a352a2512170a34052a6a296a395a284a184a0848273817321738073925342536532537143714071427032707310))).map Grid.toRows)
private def box27739_7_gram6_run0 : Option (Grid 12) := box27739_7_gram6_run0Rows.map Grid.ofRows
private theorem box27739_7_gram6_run0_eq : (box27739_7_gram5_left.bind (run row27739Orientation.signs 26 0xa263a253a362a352a2512170a34052a6a296a395a284a184a0848273817321738073925342536532537143714071427032707310)) = box27739_7_gram6_run0 := by decide +kernel

private theorem box27739_7_gram6_run : box27739_7_gram5_left.bind (run row27739Orientation.signs 26 0xa263a253a362a352a2512170a34052a6a296a395a284a184a0848273817321738073925342536532537143714071427032707310) = box27739_7_gram6_run0 :=
  box27739_7_gram6_run0_eq

def box27739_7_gram6 : Tree 12 := .close 26 0xa263a253a362a352a2512170a34052a6a296a395a284a184a0848273817321738073925342536532537143714071427032707310
private theorem box27739_7_gram6_checked : box27739_7_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box27739_7_gram6_run (by decide +kernel)

private def box27739_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_7_gram5_right.bind (run row27739Orientation.signs 23 0x86a5867565bab6846532867164715341b590954086a561a5b0a4b084617390537632653243718071507132707310))).map Grid.toRows)
private def box27739_7_gram7_run0 : Option (Grid 12) := box27739_7_gram7_run0Rows.map Grid.ofRows
private theorem box27739_7_gram7_run0_eq : (box27739_7_gram5_right.bind (run row27739Orientation.signs 23 0x86a5867565bab6846532867164715341b590954086a561a5b0a4b084617390537632653243718071507132707310)) = box27739_7_gram7_run0 := by decide +kernel

private theorem box27739_7_gram7_run : box27739_7_gram5_right.bind (run row27739Orientation.signs 23 0x86a5867565bab6846532867164715341b590954086a561a5b0a4b084617390537632653243718071507132707310) = box27739_7_gram7_run0 :=
  box27739_7_gram7_run0_eq

def box27739_7_gram7 : Tree 12 := .close 23 0x86a5867565bab6846532867164715341b590954086a561a5b0a4b084617390537632653243718071507132707310
private theorem box27739_7_gram7_checked : box27739_7_gram7.checkToFrom row27739Orientation.signs (fun _ => false) box27739_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27739_7_gram7_run (by decide +kernel)

def box27739_7_gram5 : Tree 12 := .split 20 0xa9409540b695b59390539540534140314350b384a0846593b0839053534140314350437150717310 0 7 (125137080039564) box27739_7_gram6 box27739_7_gram7
private theorem box27739_7_gram5_checked : box27739_7_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27739_7_gram5_run box27739_7_gram5_left_eq box27739_7_gram5_right_eq box27739_7_gram6_checked box27739_7_gram7_checked

def box27739_7_gram3 : Tree 12 := .split 0 0x0 0 7 (116368937114644) box27739_7_gram4 box27739_7_gram5
private theorem box27739_7_gram3_checked : box27739_7_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27739_7_gram3_run box27739_7_gram3_left_eq box27739_7_gram3_right_eq box27739_7_gram4_checked box27739_7_gram5_checked

private def box27739_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_7_gram2_right.bind (run row27739Orientation.signs 18 0x6532325065bab69565325341b59032509540b084b0839053537143718071507140717310))).map Grid.toRows)
private def box27739_7_gram8_run0 : Option (Grid 12) := box27739_7_gram8_run0Rows.map Grid.ofRows
private theorem box27739_7_gram8_run0_eq : (box27739_7_gram2_right.bind (run row27739Orientation.signs 18 0x6532325065bab69565325341b59032509540b084b0839053537143718071507140717310)) = box27739_7_gram8_run0 := by decide +kernel

private theorem box27739_7_gram8_run : box27739_7_gram2_right.bind (run row27739Orientation.signs 18 0x6532325065bab69565325341b59032509540b084b0839053537143718071507140717310) = box27739_7_gram8_run0 :=
  box27739_7_gram8_run0_eq

def box27739_7_gram8 : Tree 12 := .close 18 0x6532325065bab69565325341b59032509540b084b0839053537143718071507140717310
private theorem box27739_7_gram8_checked : box27739_7_gram8.checkToFrom row27739Orientation.signs (fun _ => false) box27739_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27739_7_gram8_run (by decide +kernel)

def box27739_7_gram2 : Tree 12 := .split 5 0xb3844350905380715071 0 7 (133905222964485) box27739_7_gram3 box27739_7_gram8
private theorem box27739_7_gram2_checked : box27739_7_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_7_gram2_run box27739_7_gram2_left_eq box27739_7_gram2_right_eq box27739_7_gram3_checked box27739_7_gram8_checked

def box27739_7_gram0 : Tree 12 := .split 12 0xa18470545021215032107395a8b48653a052857184718541 0 7 (98832651264804) box27739_7_gram1 box27739_7_gram2
private theorem box27739_7_gram0_checked : box27739_7_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_7_start = true :=
  Tree.checkToFrom_split_eq box27739_7_gram0_run box27739_7_gram0_left_eq box27739_7_gram0_right_eq box27739_7_gram1_checked box27739_7_gram2_checked

def box27739_7 : CoherenceTree 12 := .box box27739_7_gram0

theorem box27739_7_checked : box27739_7.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27739_7_gram0)
    box27739_7_start_eq box27739_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
