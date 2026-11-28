module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram341_left.bind (run row27686Orientation.signs 6 0x92309541a931403191434371))).map Grid.toRows)
private def box27686_12_gram342_run0 : Option (Grid 12) := box27686_12_gram342_run0Rows.map Grid.ofRows
private theorem box27686_12_gram342_run0_eq : (box27686_12_gram341_left.bind (run row27686Orientation.signs 6 0x92309541a931403191434371)) = box27686_12_gram342_run0 := by decide +kernel

private theorem box27686_12_gram342_run : box27686_12_gram341_left.bind (run row27686Orientation.signs 6 0x92309541a931403191434371) = box27686_12_gram342_run0 :=
  box27686_12_gram342_run0_eq

private def box27686_12_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram342_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram342_left : Option (Grid 12) := box27686_12_gram342_leftRows.map Grid.ofRows
private theorem box27686_12_gram342_left_eq : splitChild? row27686Orientation.signs box27686_12_gram342_run0 0 0 1 10 (136392300865726) false = box27686_12_gram342_left := by decide +kernel

private def box27686_12_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram342_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram342_right : Option (Grid 12) := box27686_12_gram342_rightRows.map Grid.ofRows
private theorem box27686_12_gram342_right_eq : splitChild? row27686Orientation.signs box27686_12_gram342_run0 0 0 1 10 (136392300865726) true = box27686_12_gram342_right := by decide +kernel

private theorem box27686_12_gram343_run : box27686_12_gram342_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram342_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram342_left

private def box27686_12_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram342_left 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram343_left : Option (Grid 12) := box27686_12_gram343_leftRows.map Grid.ofRows
private theorem box27686_12_gram343_left_eq : splitChild? row27686Orientation.signs box27686_12_gram342_left 0 0 3 7 (2293395587369) false = box27686_12_gram343_left := by decide +kernel

private def box27686_12_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram342_left 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram343_right : Option (Grid 12) := box27686_12_gram343_rightRows.map Grid.ofRows
private theorem box27686_12_gram343_right_eq : splitChild? row27686Orientation.signs box27686_12_gram342_left 0 0 3 7 (2293395587369) true = box27686_12_gram343_right := by decide +kernel

private def box27686_12_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram343_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_12_gram344_run0 : Option (Grid 12) := box27686_12_gram344_run0Rows.map Grid.ofRows
private theorem box27686_12_gram344_run0_eq : (box27686_12_gram343_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_12_gram344_run0 := by decide +kernel

private theorem box27686_12_gram344_run : box27686_12_gram343_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_12_gram344_run0 :=
  box27686_12_gram344_run0_eq

private def box27686_12_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram344_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram344_left : Option (Grid 12) := box27686_12_gram344_leftRows.map Grid.ofRows
private theorem box27686_12_gram344_left_eq : splitChild? row27686Orientation.signs box27686_12_gram344_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram344_left := by decide +kernel

private def box27686_12_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram344_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram344_right : Option (Grid 12) := box27686_12_gram344_rightRows.map Grid.ofRows
private theorem box27686_12_gram344_right_eq : splitChild? row27686Orientation.signs box27686_12_gram344_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram344_right := by decide +kernel

private def box27686_12_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram344_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37197417031))).map Grid.toRows)
private def box27686_12_gram345_run0 : Option (Grid 12) := box27686_12_gram345_run0Rows.map Grid.ofRows
private theorem box27686_12_gram345_run0_eq : (box27686_12_gram344_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37197417031)) = box27686_12_gram345_run0 := by decide +kernel

private theorem box27686_12_gram345_run : box27686_12_gram344_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37197417031) = box27686_12_gram345_run0 :=
  box27686_12_gram345_run0_eq

def box27686_12_gram345 : Tree 12 := .close 8 0x73a887939871974087a3a37197417031
private theorem box27686_12_gram345_checked : box27686_12_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram344_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram345_run (by decide +kernel)

private def box27686_12_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram344_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b281b1a5b265b57382735273817387a1ba81b78153718741b19875a3b1938173b398b7949174879384939783987321739871847132709740843087a380a3a07375a1a371437197417031))).map Grid.toRows)
private def box27686_12_gram346_run0 : Option (Grid 12) := box27686_12_gram346_run0Rows.map Grid.ofRows
private theorem box27686_12_gram346_run0_eq : (box27686_12_gram344_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b281b1a5b265b57382735273817387a1ba81b78153718741b19875a3b1938173b398b7949174879384939783987321739871847132709740843087a380a3a07375a1a371437197417031)) = box27686_12_gram346_run0 := by decide +kernel

private def box27686_12_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram346_run0.bind (run row27686Orientation.signs 8 0x52b6b573b732b281b1a5b265b5738273))).map Grid.toRows)
private def box27686_12_gram346_run32 : Option (Grid 12) := box27686_12_gram346_run32Rows.map Grid.ofRows
private theorem box27686_12_gram346_run32_eq : (box27686_12_gram346_run0.bind (run row27686Orientation.signs 8 0x52b6b573b732b281b1a5b265b5738273)) = box27686_12_gram346_run32 := by decide +kernel

private theorem box27686_12_gram346_run : box27686_12_gram344_right.bind (run row27686Orientation.signs 40 0x52b6b573b732b281b1a5b265b57382735273817387a1ba81b78153718741b19875a3b1938173b398b7949174879384939783987321739871847132709740843087a380a3a07375a1a371437197417031) = box27686_12_gram346_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b573b732b281b1a5b265b57382735273817387a1ba81b78153718741b19875a3b1938173b398b7949174879384939783987321739871847132709740843087a380a3a07375a1a371437197417031 box27686_12_gram346_run0_eq (box27686_12_gram346_run32_eq)

def box27686_12_gram346 : Tree 12 := .close 40 0x52b6b573b732b281b1a5b265b57382735273817387a1ba81b78153718741b19875a3b1938173b398b7949174879384939783987321739871847132709740843087a380a3a07375a1a371437197417031
private theorem box27686_12_gram346_checked : box27686_12_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram344_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram346_run (by decide +kernel)

def box27686_12_gram344 : Tree 12 := .split 3 0x403191434371 1 7 (-101493843031803) box27686_12_gram345 box27686_12_gram346
private theorem box27686_12_gram344_checked : box27686_12_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram343_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram344_run box27686_12_gram344_left_eq box27686_12_gram344_right_eq box27686_12_gram345_checked box27686_12_gram346_checked

private theorem box27686_12_gram347_run : box27686_12_gram343_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram343_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram343_right

private def box27686_12_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram343_right 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram347_left : Option (Grid 12) := box27686_12_gram347_leftRows.map Grid.ofRows
private theorem box27686_12_gram347_left_eq : splitChild? row27686Orientation.signs box27686_12_gram343_right 0 0 1 7 (-101493843031803) false = box27686_12_gram347_left := by decide +kernel

private def box27686_12_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram343_right 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram347_right : Option (Grid 12) := box27686_12_gram347_rightRows.map Grid.ofRows
private theorem box27686_12_gram347_right_eq : splitChild? row27686Orientation.signs box27686_12_gram343_right 0 0 1 7 (-101493843031803) true = box27686_12_gram347_right := by decide +kernel

private def box27686_12_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram347_left.bind (run row27686Orientation.signs 16 0x40a880a7a09487938493a983a07380739871974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_12_gram348_run0 : Option (Grid 12) := box27686_12_gram348_run0Rows.map Grid.ofRows
private theorem box27686_12_gram348_run0_eq : (box27686_12_gram347_left.bind (run row27686Orientation.signs 16 0x40a880a7a09487938493a983a07380739871974087a3a471a371437197417031)) = box27686_12_gram348_run0 := by decide +kernel

private theorem box27686_12_gram348_run : box27686_12_gram347_left.bind (run row27686Orientation.signs 16 0x40a880a7a09487938493a983a07380739871974087a3a471a371437197417031) = box27686_12_gram348_run0 :=
  box27686_12_gram348_run0_eq

def box27686_12_gram348 : Tree 12 := .close 16 0x40a880a7a09487938493a983a07380739871974087a3a471a371437197417031
private theorem box27686_12_gram348_checked : box27686_12_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram347_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram348_run (by decide +kernel)

private def box27686_12_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram347_right.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b1a5b2659174b2a397839873b573a2738273817387a1ba81b7818741a341a490a9409740b198b19381739073a09184718741b398b79491748493a9839783987381738471874184a09740981087a3849352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_12_gram349_run0 : Option (Grid 12) := box27686_12_gram349_run0Rows.map Grid.ofRows
private theorem box27686_12_gram349_run0_eq : (box27686_12_gram347_right.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b1a5b2659174b2a397839873b573a2738273817387a1ba81b7818741a341a490a9409740b198b19381739073a09184718741b398b79491748493a9839783987381738471874184a09740981087a3849352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031)) = box27686_12_gram349_run0 := by decide +kernel

private def box27686_12_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram349_run0.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b1a5b2659174b2a397839873b573a2738273817387a1ba81b7818741a341a490a9409740b198b19381739073a09184718741b398))).map Grid.toRows)
private def box27686_12_gram349_run32 : Option (Grid 12) := box27686_12_gram349_run32Rows.map Grid.ofRows
private theorem box27686_12_gram349_run32_eq : (box27686_12_gram349_run0.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b1a5b2659174b2a397839873b573a2738273817387a1ba81b7818741a341a490a9409740b198b19381739073a09184718741b398)) = box27686_12_gram349_run32 := by decide +kernel

private theorem box27686_12_gram349_run : box27686_12_gram347_right.bind (run row27686Orientation.signs 64 0xb562b532b281b398b19852b6b1a5b2659174b2a397839873b573a2738273817387a1ba81b7818741a341a490a9409740b198b19381739073a09184718741b398b79491748493a9839783987381738471874184a09740981087a3849352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031) = box27686_12_gram349_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb562b532b281b398b19852b6b1a5b2659174b2a397839873b573a2738273817387a1ba81b7818741a341a490a9409740b198b19381739073a09184718741b398b79491748493a9839783987381738471874184a09740981087a3849352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031 box27686_12_gram349_run0_eq (box27686_12_gram349_run32_eq)

def box27686_12_gram349 : Tree 12 := .close 64 0xb562b532b281b398b19852b6b1a5b2659174b2a397839873b573a2738273817387a1ba81b7818741a341a490a9409740b198b19381739073a09184718741b398b79491748493a9839783987381738471874184a09740981087a3849352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_12_gram349_checked : box27686_12_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram347_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram349_run (by decide +kernel)

def box27686_12_gram347 : Tree 12 := .split 0 0x0 1 7 (-101493843031803) box27686_12_gram348 box27686_12_gram349
private theorem box27686_12_gram347_checked : box27686_12_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram343_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram347_run box27686_12_gram347_left_eq box27686_12_gram347_right_eq box27686_12_gram348_checked box27686_12_gram349_checked

def box27686_12_gram343 : Tree 12 := .split 0 0x0 3 7 (2293395587369) box27686_12_gram344 box27686_12_gram347
private theorem box27686_12_gram343_checked : box27686_12_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram342_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram343_run box27686_12_gram343_left_eq box27686_12_gram343_right_eq box27686_12_gram344_checked box27686_12_gram347_checked

private theorem box27686_12_gram350_run : box27686_12_gram342_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram342_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram342_right

private def box27686_12_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram342_right 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram350_left : Option (Grid 12) := box27686_12_gram350_leftRows.map Grid.ofRows
private theorem box27686_12_gram350_left_eq : splitChild? row27686Orientation.signs box27686_12_gram342_right 0 0 3 7 (2293395587369) false = box27686_12_gram350_left := by decide +kernel

private def box27686_12_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram342_right 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram350_right : Option (Grid 12) := box27686_12_gram350_rightRows.map Grid.ofRows
private theorem box27686_12_gram350_right_eq : splitChild? row27686Orientation.signs box27686_12_gram342_right 0 0 3 7 (2293395587369) true = box27686_12_gram350_right := by decide +kernel

private def box27686_12_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram350_left.bind (run row27686Orientation.signs 6 0x983140313270914343717031))).map Grid.toRows)
private def box27686_12_gram351_run0 : Option (Grid 12) := box27686_12_gram351_run0Rows.map Grid.ofRows
private theorem box27686_12_gram351_run0_eq : (box27686_12_gram350_left.bind (run row27686Orientation.signs 6 0x983140313270914343717031)) = box27686_12_gram351_run0 := by decide +kernel

private theorem box27686_12_gram351_run : box27686_12_gram350_left.bind (run row27686Orientation.signs 6 0x983140313270914343717031) = box27686_12_gram351_run0 :=
  box27686_12_gram351_run0_eq

private def box27686_12_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram351_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram351_left : Option (Grid 12) := box27686_12_gram351_leftRows.map Grid.ofRows
private theorem box27686_12_gram351_left_eq : splitChild? row27686Orientation.signs box27686_12_gram351_run0 0 0 1 10 (148025120143701) false = box27686_12_gram351_left := by decide +kernel

private def box27686_12_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram351_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram351_right : Option (Grid 12) := box27686_12_gram351_rightRows.map Grid.ofRows
private theorem box27686_12_gram351_right_eq : splitChild? row27686Orientation.signs box27686_12_gram351_run0 0 0 1 10 (148025120143701) true = box27686_12_gram351_right := by decide +kernel

private theorem box27686_12_gram352_run : box27686_12_gram351_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram351_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram351_left

private def box27686_12_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram351_left 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram352_left : Option (Grid 12) := box27686_12_gram352_leftRows.map Grid.ofRows
private theorem box27686_12_gram352_left_eq : splitChild? row27686Orientation.signs box27686_12_gram351_left 0 0 1 7 (-101493843031803) false = box27686_12_gram352_left := by decide +kernel

private def box27686_12_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram351_left 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram352_right : Option (Grid 12) := box27686_12_gram352_rightRows.map Grid.ofRows
private theorem box27686_12_gram352_right_eq : splitChild? row27686Orientation.signs box27686_12_gram351_left 0 0 1 7 (-101493843031803) true = box27686_12_gram352_right := by decide +kernel

private def box27686_12_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram352_left.bind (run row27686Orientation.signs 32 0xb253b562b532b3a952b6b265b2a3b573a273b781a940b3a9b398b794b194917497a390a38793a98398735273879198715371a341a04140313270a940974087a3a073914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_12_gram353_run0 : Option (Grid 12) := box27686_12_gram353_run0Rows.map Grid.ofRows
private theorem box27686_12_gram353_run0_eq : (box27686_12_gram352_left.bind (run row27686Orientation.signs 32 0xb253b562b532b3a952b6b265b2a3b573a273b781a940b3a9b398b794b194917497a390a38793a98398735273879198715371a341a04140313270a940974087a3a073914375a1a471a371437197417031)) = box27686_12_gram353_run0 := by decide +kernel

private def box27686_12_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram353_run0.bind (run row27686Orientation.signs 8 0xb253b562b532b3a952b6b265b2a3b573))).map Grid.toRows)
private def box27686_12_gram353_run32 : Option (Grid 12) := box27686_12_gram353_run32Rows.map Grid.ofRows
private theorem box27686_12_gram353_run32_eq : (box27686_12_gram353_run0.bind (run row27686Orientation.signs 8 0xb253b562b532b3a952b6b265b2a3b573)) = box27686_12_gram353_run32 := by decide +kernel

private theorem box27686_12_gram353_run : box27686_12_gram352_left.bind (run row27686Orientation.signs 40 0xb253b562b532b3a952b6b265b2a3b573a273b781a940b3a9b398b794b194917497a390a38793a98398735273879198715371a341a04140313270a940974087a3a073914375a1a471a371437197417031) = box27686_12_gram353_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb253b562b532b3a952b6b265b2a3b573a273b781a940b3a9b398b794b194917497a390a38793a98398735273879198715371a341a04140313270a940974087a3a073914375a1a471a371437197417031 box27686_12_gram353_run0_eq (box27686_12_gram353_run32_eq)

def box27686_12_gram353 : Tree 12 := .close 40 0xb253b562b532b3a952b6b265b2a3b573a273b781a940b3a9b398b794b194917497a390a38793a98398735273879198715371a341a04140313270a940974087a3a073914375a1a471a371437197417031
private theorem box27686_12_gram353_checked : box27686_12_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram352_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram353_run (by decide +kernel)

private def box27686_12_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram352_right.bind (run row27686Orientation.signs 32 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a59671a621862161a576929671a62161a5b5737692a621961061a5b78395738273a653635292a0a94091406320b398b79497a392a390a38793a983987391736052a0515031a9409840974087a38493a273527321738073987184715371a051a341a04140313270974084a787a3507387a175a1a471a371437197417031))).map Grid.toRows)
private def box27686_12_gram354_run0 : Option (Grid 12) := box27686_12_gram354_run0Rows.map Grid.ofRows
private theorem box27686_12_gram354_run0_eq : (box27686_12_gram352_right.bind (run row27686Orientation.signs 32 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a59671a621862161a576929671a62161a5b5737692a621961061a5b78395738273a653635292a0a94091406320b398b79497a392a390a38793a983987391736052a0515031a9409840974087a38493a273527321738073987184715371a051a341a04140313270974084a787a3507387a175a1a471a371437197417031)) = box27686_12_gram354_run0 := by decide +kernel

private def box27686_12_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram354_run0.bind (run row27686Orientation.signs 32 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a59671a621862161a576929671a62161a5b5737692a621961061a5b78395738273a653635292a0a94091406320b398b79497a392a390a38793a9839873))).map Grid.toRows)
private def box27686_12_gram354_run32 : Option (Grid 12) := box27686_12_gram354_run32Rows.map Grid.ofRows
private theorem box27686_12_gram354_run32_eq : (box27686_12_gram354_run0.bind (run row27686Orientation.signs 32 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a59671a621862161a576929671a62161a5b5737692a621961061a5b78395738273a653635292a0a94091406320b398b79497a392a390a38793a9839873)) = box27686_12_gram354_run32 := by decide +kernel

private def box27686_12_gram354_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram354_run32.bind (run row27686Orientation.signs 17 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b8))).map Grid.toRows)
private def box27686_12_gram354_run64 : Option (Grid 12) := box27686_12_gram354_run64Rows.map Grid.ofRows
private theorem box27686_12_gram354_run64_eq : (box27686_12_gram354_run32.bind (run row27686Orientation.signs 17 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b8)) = box27686_12_gram354_run64 := by decide +kernel

private theorem box27686_12_gram354_run : box27686_12_gram352_right.bind (run row27686Orientation.signs 81 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a59671a621862161a576929671a62161a5b5737692a621961061a5b78395738273a653635292a0a94091406320b398b79497a392a390a38793a983987391736052a0515031a9409840974087a38493a273527321738073987184715371a051a341a04140313270974084a787a3507387a175a1a471a371437197417031) = box27686_12_gram354_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a59671a621862161a576929671a62161a5b5737692a621961061a5b78395738273a653635292a0a94091406320b398b79497a392a390a38793a983987391736052a0515031a9409840974087a38493a273527321738073987184715371a051a341a04140313270974084a787a3507387a175a1a471a371437197417031 box27686_12_gram354_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a59671a621862161a576929671a62161a5b5737692a621961061a5b78395738273a653635292a0a94091406320b398b79497a392a390a38793a9839873 box27686_12_gram354_run32_eq (box27686_12_gram354_run64_eq))

def box27686_12_gram354 : Tree 12 := .close 81 0x96737692637297627691968186b963b996b8b39898b696a561a5a621862186b996b895b661a59671a621862161a576929671a62161a5b5737692a621961061a5b78395738273a653635292a0a94091406320b398b79497a392a390a38793a983987391736052a0515031a9409840974087a38493a273527321738073987184715371a051a341a04140313270974084a787a3507387a175a1a471a371437197417031
private theorem box27686_12_gram354_checked : box27686_12_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram352_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram354_run (by decide +kernel)

def box27686_12_gram352 : Tree 12 := .split 0 0x0 1 7 (-101493843031803) box27686_12_gram353 box27686_12_gram354
private theorem box27686_12_gram352_checked : box27686_12_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram351_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram352_run box27686_12_gram352_left_eq box27686_12_gram352_right_eq box27686_12_gram353_checked box27686_12_gram354_checked

private def box27686_12_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram351_right.bind (run row27686Orientation.signs 11 0x87a375a380a38493a341a04184a787a387a1a471a341))).map Grid.toRows)
private def box27686_12_gram355_run0 : Option (Grid 12) := box27686_12_gram355_run0Rows.map Grid.ofRows
private theorem box27686_12_gram355_run0_eq : (box27686_12_gram351_right.bind (run row27686Orientation.signs 11 0x87a375a380a38493a341a04184a787a387a1a471a341)) = box27686_12_gram355_run0 := by decide +kernel

private theorem box27686_12_gram355_run : box27686_12_gram351_right.bind (run row27686Orientation.signs 11 0x87a375a380a38493a341a04184a787a387a1a471a341) = box27686_12_gram355_run0 :=
  box27686_12_gram355_run0_eq

private def box27686_12_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram355_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram355_left : Option (Grid 12) := box27686_12_gram355_leftRows.map Grid.ofRows
private theorem box27686_12_gram355_left_eq : splitChild? row27686Orientation.signs box27686_12_gram355_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram355_left := by decide +kernel

private def box27686_12_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram355_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram355_right : Option (Grid 12) := box27686_12_gram355_rightRows.map Grid.ofRows
private theorem box27686_12_gram355_right_eq : splitChild? row27686Orientation.signs box27686_12_gram355_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram355_right := by decide +kernel

private def box27686_12_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram355_left.bind (run row27686Orientation.signs 23 0xb783b3988793987397409073b79497839873974087a375a35371a34140319840807375a1a4718471437197417031))).map Grid.toRows)
private def box27686_12_gram356_run0 : Option (Grid 12) := box27686_12_gram356_run0Rows.map Grid.ofRows
private theorem box27686_12_gram356_run0_eq : (box27686_12_gram355_left.bind (run row27686Orientation.signs 23 0xb783b3988793987397409073b79497839873974087a375a35371a34140319840807375a1a4718471437197417031)) = box27686_12_gram356_run0 := by decide +kernel

private theorem box27686_12_gram356_run : box27686_12_gram355_left.bind (run row27686Orientation.signs 23 0xb783b3988793987397409073b79497839873974087a375a35371a34140319840807375a1a4718471437197417031) = box27686_12_gram356_run0 :=
  box27686_12_gram356_run0_eq

private def box27686_12_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram356_run0 0 0 3 7 (-3703540322814) false).map Grid.toRows)
private def box27686_12_gram356_left : Option (Grid 12) := box27686_12_gram356_leftRows.map Grid.ofRows
private theorem box27686_12_gram356_left_eq : splitChild? row27686Orientation.signs box27686_12_gram356_run0 0 0 3 7 (-3703540322814) false = box27686_12_gram356_left := by decide +kernel

private def box27686_12_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram356_run0 0 0 3 7 (-3703540322814) true).map Grid.toRows)
private def box27686_12_gram356_right : Option (Grid 12) := box27686_12_gram356_rightRows.map Grid.ofRows
private theorem box27686_12_gram356_right_eq : splitChild? row27686Orientation.signs box27686_12_gram356_run0 0 0 3 7 (-3703540322814) true = box27686_12_gram356_right := by decide +kernel

private def box27686_12_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram356_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a8b39852b6b265b2a39873b573a27382735273ba323270a940b398b265b79487a375a3879397839873b573a2735273a073a371537170313270))).map Grid.toRows)
private def box27686_12_gram357_run0 : Option (Grid 12) := box27686_12_gram357_run0Rows.map Grid.ofRows
private theorem box27686_12_gram357_run0_eq : (box27686_12_gram356_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a8b39852b6b265b2a39873b573a27382735273ba323270a940b398b265b79487a375a3879397839873b573a2735273a073a371537170313270)) = box27686_12_gram357_run0 := by decide +kernel

private def box27686_12_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram357_run0.bind (run row27686Orientation.signs 3 0xb253b562b352))).map Grid.toRows)
private def box27686_12_gram357_run32 : Option (Grid 12) := box27686_12_gram357_run32Rows.map Grid.ofRows
private theorem box27686_12_gram357_run32_eq : (box27686_12_gram357_run0.bind (run row27686Orientation.signs 3 0xb253b562b352)) = box27686_12_gram357_run32 := by decide +kernel

private theorem box27686_12_gram357_run : box27686_12_gram356_left.bind (run row27686Orientation.signs 35 0xb253b562b352b532b3a9a9b8b2a8b39852b6b265b2a39873b573a27382735273ba323270a940b398b265b79487a375a3879397839873b573a2735273a073a371537170313270) = box27686_12_gram357_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb253b562b352b532b3a9a9b8b2a8b39852b6b265b2a39873b573a27382735273ba323270a940b398b265b79487a375a3879397839873b573a2735273a073a371537170313270 box27686_12_gram357_run0_eq (box27686_12_gram357_run32_eq)

def box27686_12_gram357 : Tree 12 := .close 35 0xb253b562b352b532b3a9a9b8b2a8b39852b6b265b2a39873b573a27382735273ba323270a940b398b265b79487a375a3879397839873b573a2735273a073a371537170313270
private theorem box27686_12_gram357_checked : box27686_12_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram356_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram357_run (by decide +kernel)

private def box27686_12_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram356_right.bind (run row27686Orientation.signs 32 0xb562b532b3a9a9b8b2a852b6b265b2a39873b573a27382735273ba3253713270a9409740b398b265b79487a375a38793b78397839873b573a2735273a0739073537170313270))).map Grid.toRows)
private def box27686_12_gram358_run0 : Option (Grid 12) := box27686_12_gram358_run0Rows.map Grid.ofRows
private theorem box27686_12_gram358_run0_eq : (box27686_12_gram356_right.bind (run row27686Orientation.signs 32 0xb562b532b3a9a9b8b2a852b6b265b2a39873b573a27382735273ba3253713270a9409740b398b265b79487a375a38793b78397839873b573a2735273a0739073537170313270)) = box27686_12_gram358_run0 := by decide +kernel

private def box27686_12_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram358_run0.bind (run row27686Orientation.signs 3 0xb562b532b3a9))).map Grid.toRows)
private def box27686_12_gram358_run32 : Option (Grid 12) := box27686_12_gram358_run32Rows.map Grid.ofRows
private theorem box27686_12_gram358_run32_eq : (box27686_12_gram358_run0.bind (run row27686Orientation.signs 3 0xb562b532b3a9)) = box27686_12_gram358_run32 := by decide +kernel

private theorem box27686_12_gram358_run : box27686_12_gram356_right.bind (run row27686Orientation.signs 35 0xb562b532b3a9a9b8b2a852b6b265b2a39873b573a27382735273ba3253713270a9409740b398b265b79487a375a38793b78397839873b573a2735273a0739073537170313270) = box27686_12_gram358_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb562b532b3a9a9b8b2a852b6b265b2a39873b573a27382735273ba3253713270a9409740b398b265b79487a375a38793b78397839873b573a2735273a0739073537170313270 box27686_12_gram358_run0_eq (box27686_12_gram358_run32_eq)

def box27686_12_gram358 : Tree 12 := .close 35 0xb562b532b3a9a9b8b2a852b6b265b2a39873b573a27382735273ba3253713270a9409740b398b265b79487a375a38793b78397839873b573a2735273a0739073537170313270
private theorem box27686_12_gram358_checked : box27686_12_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram356_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram358_run (by decide +kernel)

def box27686_12_gram356 : Tree 12 := .split 23 0xb783b3988793987397409073b79497839873974087a375a35371a34140319840807375a1a4718471437197417031 3 7 (-3703540322814) box27686_12_gram357 box27686_12_gram358
private theorem box27686_12_gram356_checked : box27686_12_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram355_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram356_run box27686_12_gram356_left_eq box27686_12_gram356_right_eq box27686_12_gram357_checked box27686_12_gram358_checked

private def box27686_12_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram355_right.bind (run row27686Orientation.signs 32 0xa965a6936372956276919681862186b996b861a59873957391739671a651a621862192a0a940974086b996b861a590a376a29671a0515031a621862161a5827376a2a62161a5a6758793978398739173a653635297409140632087a375a392a39283a27382735273217360525371a341503140313270a940984075a38493a9835273a0738073507375a1a4718471a371637153714371974170319840))).map Grid.toRows)
private def box27686_12_gram359_run0 : Option (Grid 12) := box27686_12_gram359_run0Rows.map Grid.ofRows
private theorem box27686_12_gram359_run0_eq : (box27686_12_gram355_right.bind (run row27686Orientation.signs 32 0xa965a6936372956276919681862186b996b861a59873957391739671a651a621862192a0a940974086b996b861a590a376a29671a0515031a621862161a5827376a2a62161a5a6758793978398739173a653635297409140632087a375a392a39283a27382735273217360525371a341503140313270a940984075a38493a9835273a0738073507375a1a4718471a371637153714371974170319840)) = box27686_12_gram359_run0 := by decide +kernel

private def box27686_12_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram359_run0.bind (run row27686Orientation.signs 32 0xa965a6936372956276919681862186b996b861a59873957391739671a651a621862192a0a940974086b996b861a590a376a29671a0515031a621862161a5827376a2a62161a5a6758793978398739173a653635297409140632087a3))).map Grid.toRows)
private def box27686_12_gram359_run32 : Option (Grid 12) := box27686_12_gram359_run32Rows.map Grid.ofRows
private theorem box27686_12_gram359_run32_eq : (box27686_12_gram359_run0.bind (run row27686Orientation.signs 32 0xa965a6936372956276919681862186b996b861a59873957391739671a651a621862192a0a940974086b996b861a590a376a29671a0515031a621862161a5827376a2a62161a5a6758793978398739173a653635297409140632087a3)) = box27686_12_gram359_run32 := by decide +kernel

private def box27686_12_gram359_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram359_run32.bind (run row27686Orientation.signs 14 0xa965a6936372956276919681862186b996b861a59873957391739671))).map Grid.toRows)
private def box27686_12_gram359_run64 : Option (Grid 12) := box27686_12_gram359_run64Rows.map Grid.ofRows
private theorem box27686_12_gram359_run64_eq : (box27686_12_gram359_run32.bind (run row27686Orientation.signs 14 0xa965a6936372956276919681862186b996b861a59873957391739671)) = box27686_12_gram359_run64 := by decide +kernel

private theorem box27686_12_gram359_run : box27686_12_gram355_right.bind (run row27686Orientation.signs 78 0xa965a6936372956276919681862186b996b861a59873957391739671a651a621862192a0a940974086b996b861a590a376a29671a0515031a621862161a5827376a2a62161a5a6758793978398739173a653635297409140632087a375a392a39283a27382735273217360525371a341503140313270a940984075a38493a9835273a0738073507375a1a4718471a371637153714371974170319840) = box27686_12_gram359_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xa965a6936372956276919681862186b996b861a59873957391739671a651a621862192a0a940974086b996b861a590a376a29671a0515031a621862161a5827376a2a62161a5a6758793978398739173a653635297409140632087a375a392a39283a27382735273217360525371a341503140313270a940984075a38493a9835273a0738073507375a1a4718471a371637153714371974170319840 box27686_12_gram359_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xa965a6936372956276919681862186b996b861a59873957391739671a651a621862192a0a940974086b996b861a590a376a29671a0515031a621862161a5827376a2a62161a5a6758793978398739173a653635297409140632087a3 box27686_12_gram359_run32_eq (box27686_12_gram359_run64_eq))

def box27686_12_gram359 : Tree 12 := .close 78 0xa965a6936372956276919681862186b996b861a59873957391739671a651a621862192a0a940974086b996b861a590a376a29671a0515031a621862161a5827376a2a62161a5a6758793978398739173a653635297409140632087a375a392a39283a27382735273217360525371a341503140313270a940984075a38493a9835273a0738073507375a1a4718471a371637153714371974170319840
private theorem box27686_12_gram359_checked : box27686_12_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram355_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram359_run (by decide +kernel)

def box27686_12_gram355 : Tree 12 := .split 11 0x87a375a380a38493a341a04184a787a387a1a471a341 1 7 (-101493843031803) box27686_12_gram356 box27686_12_gram359
private theorem box27686_12_gram355_checked : box27686_12_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram351_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram355_run box27686_12_gram355_left_eq box27686_12_gram355_right_eq box27686_12_gram356_checked box27686_12_gram359_checked

def box27686_12_gram351 : Tree 12 := .split 6 0x983140313270914343717031 1 10 (148025120143701) box27686_12_gram352 box27686_12_gram355
private theorem box27686_12_gram351_checked : box27686_12_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram350_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram351_run box27686_12_gram351_left_eq box27686_12_gram351_right_eq box27686_12_gram352_checked box27686_12_gram355_checked

private def box27686_12_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram350_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_12_gram360_run0 : Option (Grid 12) := box27686_12_gram360_run0Rows.map Grid.ofRows
private theorem box27686_12_gram360_run0_eq : (box27686_12_gram350_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_12_gram360_run0 := by decide +kernel

private theorem box27686_12_gram360_run : box27686_12_gram350_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_12_gram360_run0 :=
  box27686_12_gram360_run0_eq

private def box27686_12_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram360_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram360_left : Option (Grid 12) := box27686_12_gram360_leftRows.map Grid.ofRows
private theorem box27686_12_gram360_left_eq : splitChild? row27686Orientation.signs box27686_12_gram360_run0 0 0 1 10 (148025120143701) false = box27686_12_gram360_left := by decide +kernel

private def box27686_12_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram360_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram360_right : Option (Grid 12) := box27686_12_gram360_rightRows.map Grid.ofRows
private theorem box27686_12_gram360_right_eq : splitChild? row27686Orientation.signs box27686_12_gram360_run0 0 0 1 10 (148025120143701) true = box27686_12_gram360_right := by decide +kernel

private def box27686_12_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram360_left.bind (run row27686Orientation.signs 5 0x857387a3a34175a1a471))).map Grid.toRows)
private def box27686_12_gram361_run0 : Option (Grid 12) := box27686_12_gram361_run0Rows.map Grid.ofRows
private theorem box27686_12_gram361_run0_eq : (box27686_12_gram360_left.bind (run row27686Orientation.signs 5 0x857387a3a34175a1a471)) = box27686_12_gram361_run0 := by decide +kernel

private theorem box27686_12_gram361_run : box27686_12_gram360_left.bind (run row27686Orientation.signs 5 0x857387a3a34175a1a471) = box27686_12_gram361_run0 :=
  box27686_12_gram361_run0_eq

private def box27686_12_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram361_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram361_left : Option (Grid 12) := box27686_12_gram361_leftRows.map Grid.ofRows
private theorem box27686_12_gram361_left_eq : splitChild? row27686Orientation.signs box27686_12_gram361_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram361_left := by decide +kernel

private def box27686_12_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram361_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram361_right : Option (Grid 12) := box27686_12_gram361_rightRows.map Grid.ofRows
private theorem box27686_12_gram361_right_eq : splitChild? row27686Orientation.signs box27686_12_gram361_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram361_right := by decide +kernel

private def box27686_12_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram361_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b792a34192a0a4909740b3a9b398b79492a390a3a98397839873a2739871a051a341503140313270a940974087a3a073a471a3715371437197417031))).map Grid.toRows)
private def box27686_12_gram362_run0 : Option (Grid 12) := box27686_12_gram362_run0Rows.map Grid.ofRows
private theorem box27686_12_gram362_run0_eq : (box27686_12_gram361_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b792a34192a0a4909740b3a9b398b79492a390a3a98397839873a2739871a051a341503140313270a940974087a3a073a471a3715371437197417031)) = box27686_12_gram362_run0 := by decide +kernel

private def box27686_12_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram362_run0.bind (run row27686Orientation.signs 3 0x52b6b2a3b573))).map Grid.toRows)
private def box27686_12_gram362_run32 : Option (Grid 12) := box27686_12_gram362_run32Rows.map Grid.ofRows
private theorem box27686_12_gram362_run32_eq : (box27686_12_gram362_run0.bind (run row27686Orientation.signs 3 0x52b6b2a3b573)) = box27686_12_gram362_run32 := by decide +kernel

private theorem box27686_12_gram362_run : box27686_12_gram361_left.bind (run row27686Orientation.signs 35 0x52b6b2a3b573a2735273b792a34192a0a4909740b3a9b398b79492a390a3a98397839873a2739871a051a341503140313270a940974087a3a073a471a3715371437197417031) = box27686_12_gram362_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b2a3b573a2735273b792a34192a0a4909740b3a9b398b79492a390a3a98397839873a2739871a051a341503140313270a940974087a3a073a471a3715371437197417031 box27686_12_gram362_run0_eq (box27686_12_gram362_run32_eq)

def box27686_12_gram362 : Tree 12 := .close 35 0x52b6b2a3b573a2735273b792a34192a0a4909740b3a9b398b79492a390a3a98397839873a2739871a051a341503140313270a940974087a3a073a471a3715371437197417031
private theorem box27686_12_gram362_checked : box27686_12_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram361_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram362_run (by decide +kernel)

private def box27686_12_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram361_right.bind (run row27686Orientation.signs 32 0x10535372507252b6b2a3b573b79292a0a940b3a9b398b79497a392a390a3a9839873a0515031a9409840974087a390a38493a983a27352735371a051a341503140313270a940984084a787a38493a073807350739853954387a175a154a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_12_gram363_run0 : Option (Grid 12) := box27686_12_gram363_run0Rows.map Grid.ofRows
private theorem box27686_12_gram363_run0_eq : (box27686_12_gram361_right.bind (run row27686Orientation.signs 32 0x10535372507252b6b2a3b573b79292a0a940b3a9b398b79497a392a390a3a9839873a0515031a9409840974087a390a38493a983a27352735371a051a341503140313270a940984084a787a38493a073807350739853954387a175a154a1a471a3715371437197417031)) = box27686_12_gram363_run0 := by decide +kernel

private def box27686_12_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram363_run0.bind (run row27686Orientation.signs 21 0x10535372507252b6b2a3b573b79292a0a940b3a9b398b79497a392a390a3a9839873a0515031a9409840))).map Grid.toRows)
private def box27686_12_gram363_run32 : Option (Grid 12) := box27686_12_gram363_run32Rows.map Grid.ofRows
private theorem box27686_12_gram363_run32_eq : (box27686_12_gram363_run0.bind (run row27686Orientation.signs 21 0x10535372507252b6b2a3b573b79292a0a940b3a9b398b79497a392a390a3a9839873a0515031a9409840)) = box27686_12_gram363_run32 := by decide +kernel

private theorem box27686_12_gram363_run : box27686_12_gram361_right.bind (run row27686Orientation.signs 53 0x10535372507252b6b2a3b573b79292a0a940b3a9b398b79497a392a390a3a9839873a0515031a9409840974087a390a38493a983a27352735371a051a341503140313270a940984084a787a38493a073807350739853954387a175a154a1a471a3715371437197417031) = box27686_12_gram363_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x10535372507252b6b2a3b573b79292a0a940b3a9b398b79497a392a390a3a9839873a0515031a9409840974087a390a38493a983a27352735371a051a341503140313270a940984084a787a38493a073807350739853954387a175a154a1a471a3715371437197417031 box27686_12_gram363_run0_eq (box27686_12_gram363_run32_eq)

def box27686_12_gram363 : Tree 12 := .close 53 0x10535372507252b6b2a3b573b79292a0a940b3a9b398b79497a392a390a3a9839873a0515031a9409840974087a390a38493a983a27352735371a051a341503140313270a940984084a787a38493a073807350739853954387a175a154a1a471a3715371437197417031
private theorem box27686_12_gram363_checked : box27686_12_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram361_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram363_run (by decide +kernel)

def box27686_12_gram361 : Tree 12 := .split 5 0x857387a3a34175a1a471 1 7 (-101493843031803) box27686_12_gram362 box27686_12_gram363
private theorem box27686_12_gram361_checked : box27686_12_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram360_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram361_run box27686_12_gram361_left_eq box27686_12_gram361_right_eq box27686_12_gram362_checked box27686_12_gram363_checked

private def box27686_12_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram360_right.bind (run row27686Orientation.signs 10 0x8493807384a798a387a3a341a94087a1a471a051))).map Grid.toRows)
private def box27686_12_gram364_run0 : Option (Grid 12) := box27686_12_gram364_run0Rows.map Grid.ofRows
private theorem box27686_12_gram364_run0_eq : (box27686_12_gram360_right.bind (run row27686Orientation.signs 10 0x8493807384a798a387a3a341a94087a1a471a051)) = box27686_12_gram364_run0 := by decide +kernel

private theorem box27686_12_gram364_run : box27686_12_gram360_right.bind (run row27686Orientation.signs 10 0x8493807384a798a387a3a341a94087a1a471a051) = box27686_12_gram364_run0 :=
  box27686_12_gram364_run0_eq

private def box27686_12_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram364_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram364_left : Option (Grid 12) := box27686_12_gram364_leftRows.map Grid.ofRows
private theorem box27686_12_gram364_left_eq : splitChild? row27686Orientation.signs box27686_12_gram364_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram364_left := by decide +kernel

private def box27686_12_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram364_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram364_right : Option (Grid 12) := box27686_12_gram364_rightRows.map Grid.ofRows
private theorem box27686_12_gram364_right_eq : splitChild? row27686Orientation.signs box27686_12_gram364_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram364_right := by decide +kernel

private def box27686_12_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram364_left.bind (run row27686Orientation.signs 13 0x974087a38793a34140319840974075a1a4718471437197417031))).map Grid.toRows)
private def box27686_12_gram365_run0 : Option (Grid 12) := box27686_12_gram365_run0Rows.map Grid.ofRows
private theorem box27686_12_gram365_run0_eq : (box27686_12_gram364_left.bind (run row27686Orientation.signs 13 0x974087a38793a34140319840974075a1a4718471437197417031)) = box27686_12_gram365_run0 := by decide +kernel

private theorem box27686_12_gram365_run : box27686_12_gram364_left.bind (run row27686Orientation.signs 13 0x974087a38793a34140319840974075a1a4718471437197417031) = box27686_12_gram365_run0 :=
  box27686_12_gram365_run0_eq

private def box27686_12_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram365_run0 0 0 3 7 (8290331497552) false).map Grid.toRows)
private def box27686_12_gram365_left : Option (Grid 12) := box27686_12_gram365_leftRows.map Grid.ofRows
private theorem box27686_12_gram365_left_eq : splitChild? row27686Orientation.signs box27686_12_gram365_run0 0 0 3 7 (8290331497552) false = box27686_12_gram365_left := by decide +kernel

private def box27686_12_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram365_run0 0 0 3 7 (8290331497552) true).map Grid.toRows)
private def box27686_12_gram365_right : Option (Grid 12) := box27686_12_gram365_rightRows.map Grid.ofRows
private theorem box27686_12_gram365_right_eq : splitChild? row27686Orientation.signs box27686_12_gram365_run0 0 0 3 7 (8290331497552) true = box27686_12_gram365_right := by decide +kernel

private def box27686_12_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram365_left.bind (run row27686Orientation.signs 14 0x52b6b2a3b5735273b398b794b78397839873a2733270974087a37031))).map Grid.toRows)
private def box27686_12_gram366_run0 : Option (Grid 12) := box27686_12_gram366_run0Rows.map Grid.ofRows
private theorem box27686_12_gram366_run0_eq : (box27686_12_gram365_left.bind (run row27686Orientation.signs 14 0x52b6b2a3b5735273b398b794b78397839873a2733270974087a37031)) = box27686_12_gram366_run0 := by decide +kernel

private theorem box27686_12_gram366_run : box27686_12_gram365_left.bind (run row27686Orientation.signs 14 0x52b6b2a3b5735273b398b794b78397839873a2733270974087a37031) = box27686_12_gram366_run0 :=
  box27686_12_gram366_run0_eq

def box27686_12_gram366 : Tree 12 := .close 14 0x52b6b2a3b5735273b398b794b78397839873a2733270974087a37031
private theorem box27686_12_gram366_checked : box27686_12_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram365_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram366_run (by decide +kernel)

private def box27686_12_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram365_right.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9b398b19861a5b265b18487a3b193a983b7839873b573a2735273917381732173a3413270a9409740b398b79487a387938493b78397839873a073907343717031))).map Grid.toRows)
private def box27686_12_gram367_run0 : Option (Grid 12) := box27686_12_gram367_run0Rows.map Grid.ofRows
private theorem box27686_12_gram367_run0_eq : (box27686_12_gram365_right.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9b398b19861a5b265b18487a3b193a983b7839873b573a2735273917381732173a3413270a9409740b398b79487a387938493b78397839873a073907343717031)) = box27686_12_gram367_run0 := by decide +kernel

private def box27686_12_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram367_run0.bind (run row27686Orientation.signs 12 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9))).map Grid.toRows)
private def box27686_12_gram367_run32 : Option (Grid 12) := box27686_12_gram367_run32Rows.map Grid.ofRows
private theorem box27686_12_gram367_run32_eq : (box27686_12_gram367_run0.bind (run row27686Orientation.signs 12 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9)) = box27686_12_gram367_run32 := by decide +kernel

private theorem box27686_12_gram367_run : box27686_12_gram365_right.bind (run row27686Orientation.signs 44 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9b398b19861a5b265b18487a3b193a983b7839873b573a2735273917381732173a3413270a9409740b398b79487a387938493b78397839873a073907343717031) = box27686_12_gram367_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9b398b19861a5b265b18487a3b193a983b7839873b573a2735273917381732173a3413270a9409740b398b79487a387938493b78397839873a073907343717031 box27686_12_gram367_run0_eq (box27686_12_gram367_run32_eq)

def box27686_12_gram367 : Tree 12 := .close 44 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9b398b19861a5b265b18487a3b193a983b7839873b573a2735273917381732173a3413270a9409740b398b79487a387938493b78397839873a073907343717031
private theorem box27686_12_gram367_checked : box27686_12_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram365_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram367_run (by decide +kernel)

def box27686_12_gram365 : Tree 12 := .split 13 0x974087a38793a34140319840974075a1a4718471437197417031 3 7 (8290331497552) box27686_12_gram366 box27686_12_gram367
private theorem box27686_12_gram365_checked : box27686_12_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram364_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram365_run box27686_12_gram365_left_eq box27686_12_gram365_right_eq box27686_12_gram366_checked box27686_12_gram367_checked

private def box27686_12_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram364_right.bind (run row27686Orientation.signs 32 0x7631769097607620961063a960a996b863b8b39898b661a5607276919671a651a6218621a9409740914086b996b861a590a39873827376a29671a651a6218621a94097409140631061a590a38793827376a26052a0515031a621a940974061a5a62161a5a67575a390a38793978398735371a0515031a621a940974061a5a67587a375a3a983a273527321735371a341a04140313270984097a38493914375a1a4718471a371437170319840))).map Grid.toRows)
private def box27686_12_gram368_run0 : Option (Grid 12) := box27686_12_gram368_run0Rows.map Grid.ofRows
private theorem box27686_12_gram368_run0_eq : (box27686_12_gram364_right.bind (run row27686Orientation.signs 32 0x7631769097607620961063a960a996b863b8b39898b661a5607276919671a651a6218621a9409740914086b996b861a590a39873827376a29671a651a6218621a94097409140631061a590a38793827376a26052a0515031a621a940974061a5a62161a5a67575a390a38793978398735371a0515031a621a940974061a5a67587a375a3a983a273527321735371a341a04140313270984097a38493914375a1a4718471a371437170319840)) = box27686_12_gram368_run0 := by decide +kernel

private def box27686_12_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram368_run0.bind (run row27686Orientation.signs 32 0x7631769097607620961063a960a996b863b8b39898b661a5607276919671a651a6218621a9409740914086b996b861a590a39873827376a29671a651a6218621a94097409140631061a590a38793827376a26052a0515031a621a940974061a5a62161a5a67575a390a38793))).map Grid.toRows)
private def box27686_12_gram368_run32 : Option (Grid 12) := box27686_12_gram368_run32Rows.map Grid.ofRows
private theorem box27686_12_gram368_run32_eq : (box27686_12_gram368_run0.bind (run row27686Orientation.signs 32 0x7631769097607620961063a960a996b863b8b39898b661a5607276919671a651a6218621a9409740914086b996b861a590a39873827376a29671a651a6218621a94097409140631061a590a38793827376a26052a0515031a621a940974061a5a62161a5a67575a390a38793)) = box27686_12_gram368_run32 := by decide +kernel

private def box27686_12_gram368_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram368_run32.bind (run row27686Orientation.signs 22 0x7631769097607620961063a960a996b863b8b39898b661a5607276919671a651a6218621a9409740914086b9))).map Grid.toRows)
private def box27686_12_gram368_run64 : Option (Grid 12) := box27686_12_gram368_run64Rows.map Grid.ofRows
private theorem box27686_12_gram368_run64_eq : (box27686_12_gram368_run32.bind (run row27686Orientation.signs 22 0x7631769097607620961063a960a996b863b8b39898b661a5607276919671a651a6218621a9409740914086b9)) = box27686_12_gram368_run64 := by decide +kernel

private theorem box27686_12_gram368_run : box27686_12_gram364_right.bind (run row27686Orientation.signs 86 0x7631769097607620961063a960a996b863b8b39898b661a5607276919671a651a6218621a9409740914086b996b861a590a39873827376a29671a651a6218621a94097409140631061a590a38793827376a26052a0515031a621a940974061a5a62161a5a67575a390a38793978398735371a0515031a621a940974061a5a67587a375a3a983a273527321735371a341a04140313270984097a38493914375a1a4718471a371437170319840) = box27686_12_gram368_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x7631769097607620961063a960a996b863b8b39898b661a5607276919671a651a6218621a9409740914086b996b861a590a39873827376a29671a651a6218621a94097409140631061a590a38793827376a26052a0515031a621a940974061a5a62161a5a67575a390a38793978398735371a0515031a621a940974061a5a67587a375a3a983a273527321735371a341a04140313270984097a38493914375a1a4718471a371437170319840 box27686_12_gram368_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x7631769097607620961063a960a996b863b8b39898b661a5607276919671a651a6218621a9409740914086b996b861a590a39873827376a29671a651a6218621a94097409140631061a590a38793827376a26052a0515031a621a940974061a5a62161a5a67575a390a38793 box27686_12_gram368_run32_eq (box27686_12_gram368_run64_eq))

def box27686_12_gram368 : Tree 12 := .close 86 0x7631769097607620961063a960a996b863b8b39898b661a5607276919671a651a6218621a9409740914086b996b861a590a39873827376a29671a651a6218621a94097409140631061a590a38793827376a26052a0515031a621a940974061a5a62161a5a67575a390a38793978398735371a0515031a621a940974061a5a67587a375a3a983a273527321735371a341a04140313270984097a38493914375a1a4718471a371437170319840
private theorem box27686_12_gram368_checked : box27686_12_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram364_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram368_run (by decide +kernel)

def box27686_12_gram364 : Tree 12 := .split 10 0x8493807384a798a387a3a341a94087a1a471a051 1 7 (-101493843031803) box27686_12_gram365 box27686_12_gram368
private theorem box27686_12_gram364_checked : box27686_12_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram360_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram364_run box27686_12_gram364_left_eq box27686_12_gram364_right_eq box27686_12_gram365_checked box27686_12_gram368_checked

def box27686_12_gram360 : Tree 12 := .split 2 0x50737031 1 10 (148025120143701) box27686_12_gram361 box27686_12_gram364
private theorem box27686_12_gram360_checked : box27686_12_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram350_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram360_run box27686_12_gram360_left_eq box27686_12_gram360_right_eq box27686_12_gram361_checked box27686_12_gram364_checked

def box27686_12_gram350 : Tree 12 := .split 0 0x0 3 7 (2293395587369) box27686_12_gram351 box27686_12_gram360
private theorem box27686_12_gram350_checked : box27686_12_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram342_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram350_run box27686_12_gram350_left_eq box27686_12_gram350_right_eq box27686_12_gram351_checked box27686_12_gram360_checked

def box27686_12_gram342 : Tree 12 := .split 6 0x92309541a931403191434371 1 10 (136392300865726) box27686_12_gram343 box27686_12_gram350
theorem box27686_12_gram342_checked : box27686_12_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram341_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram342_run box27686_12_gram342_left_eq box27686_12_gram342_right_eq box27686_12_gram343_checked box27686_12_gram350_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
