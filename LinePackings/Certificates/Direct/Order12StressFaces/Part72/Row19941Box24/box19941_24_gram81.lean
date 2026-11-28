module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_24_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram80_left.bind (run row19941Orientation.signs 6 0xb07370817183817387b381b3))).map Grid.toRows)
private def box19941_24_gram81_run0 : Option (Grid 12) := box19941_24_gram81_run0Rows.map Grid.ofRows
private theorem box19941_24_gram81_run0_eq : (box19941_24_gram80_left.bind (run row19941Orientation.signs 6 0xb07370817183817387b381b3)) = box19941_24_gram81_run0 := by decide +kernel

private theorem box19941_24_gram81_run : box19941_24_gram80_left.bind (run row19941Orientation.signs 6 0xb07370817183817387b381b3) = box19941_24_gram81_run0 :=
  box19941_24_gram81_run0_eq

private def box19941_24_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram81_run0 0 0 1 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram81_left : Option (Grid 12) := box19941_24_gram81_leftRows.map Grid.ofRows
private theorem box19941_24_gram81_left_eq : splitChild? row19941Orientation.signs box19941_24_gram81_run0 0 0 1 11 (60678974701466) false = box19941_24_gram81_left := by decide +kernel

private def box19941_24_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram81_run0 0 0 1 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram81_right : Option (Grid 12) := box19941_24_gram81_rightRows.map Grid.ofRows
private theorem box19941_24_gram81_right_eq : splitChild? row19941Orientation.signs box19941_24_gram81_run0 0 0 1 11 (60678974701466) true = box19941_24_gram81_right := by decide +kernel

private def box19941_24_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram81_left.bind (run row19941Orientation.signs 16 0x65326320605250b1b0737081b6716571612087b3b652605250b1b251b731b031))).map Grid.toRows)
private def box19941_24_gram82_run0 : Option (Grid 12) := box19941_24_gram82_run0Rows.map Grid.ofRows
private theorem box19941_24_gram82_run0_eq : (box19941_24_gram81_left.bind (run row19941Orientation.signs 16 0x65326320605250b1b0737081b6716571612087b3b652605250b1b251b731b031)) = box19941_24_gram82_run0 := by decide +kernel

private theorem box19941_24_gram82_run : box19941_24_gram81_left.bind (run row19941Orientation.signs 16 0x65326320605250b1b0737081b6716571612087b3b652605250b1b251b731b031) = box19941_24_gram82_run0 :=
  box19941_24_gram82_run0_eq

private def box19941_24_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram82_run0 0 0 4 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram82_left : Option (Grid 12) := box19941_24_gram82_leftRows.map Grid.ofRows
private theorem box19941_24_gram82_left_eq : splitChild? row19941Orientation.signs box19941_24_gram82_run0 0 0 4 11 (37951765890127) false = box19941_24_gram82_left := by decide +kernel

private def box19941_24_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram82_run0 0 0 4 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram82_right : Option (Grid 12) := box19941_24_gram82_rightRows.map Grid.ofRows
private theorem box19941_24_gram82_right_eq : splitChild? row19941Orientation.signs box19941_24_gram82_run0 0 0 4 11 (37951765890127) true = box19941_24_gram82_right := by decide +kernel

private def box19941_24_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram82_left.bind (run row19941Orientation.signs 2 0x43ba54b1))).map Grid.toRows)
private def box19941_24_gram83_run0 : Option (Grid 12) := box19941_24_gram83_run0Rows.map Grid.ofRows
private theorem box19941_24_gram83_run0_eq : (box19941_24_gram82_left.bind (run row19941Orientation.signs 2 0x43ba54b1)) = box19941_24_gram83_run0 := by decide +kernel

private theorem box19941_24_gram83_run : box19941_24_gram82_left.bind (run row19941Orientation.signs 2 0x43ba54b1) = box19941_24_gram83_run0 :=
  box19941_24_gram83_run0_eq

private def box19941_24_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram83_run0 0 0 3 11 (-134542403338321) false).map Grid.toRows)
private def box19941_24_gram83_left : Option (Grid 12) := box19941_24_gram83_leftRows.map Grid.ofRows
private theorem box19941_24_gram83_left_eq : splitChild? row19941Orientation.signs box19941_24_gram83_run0 0 0 3 11 (-134542403338321) false = box19941_24_gram83_left := by decide +kernel

private def box19941_24_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram83_run0 0 0 3 11 (-134542403338321) true).map Grid.toRows)
private def box19941_24_gram83_right : Option (Grid 12) := box19941_24_gram83_rightRows.map Grid.ofRows
private theorem box19941_24_gram83_right_eq : splitChild? row19941Orientation.signs box19941_24_gram83_run0 0 0 3 11 (-134542403338321) true = box19941_24_gram83_right := by decide +kernel

private def box19941_24_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram83_left.bind (run row19941Orientation.signs 16 0x904164b0612060b4918484b07183817340b187b381b3b07370b1b671b731b031))).map Grid.toRows)
private def box19941_24_gram84_run0 : Option (Grid 12) := box19941_24_gram84_run0Rows.map Grid.ofRows
private theorem box19941_24_gram84_run0_eq : (box19941_24_gram83_left.bind (run row19941Orientation.signs 16 0x904164b0612060b4918484b07183817340b187b381b3b07370b1b671b731b031)) = box19941_24_gram84_run0 := by decide +kernel

private theorem box19941_24_gram84_run : box19941_24_gram83_left.bind (run row19941Orientation.signs 16 0x904164b0612060b4918484b07183817340b187b381b3b07370b1b671b731b031) = box19941_24_gram84_run0 :=
  box19941_24_gram84_run0_eq

private def box19941_24_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram84_run0 0 0 1 11 (54997172498631) false).map Grid.toRows)
private def box19941_24_gram84_left : Option (Grid 12) := box19941_24_gram84_leftRows.map Grid.ofRows
private theorem box19941_24_gram84_left_eq : splitChild? row19941Orientation.signs box19941_24_gram84_run0 0 0 1 11 (54997172498631) false = box19941_24_gram84_left := by decide +kernel

private def box19941_24_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram84_run0 0 0 1 11 (54997172498631) true).map Grid.toRows)
private def box19941_24_gram84_right : Option (Grid 12) := box19941_24_gram84_rightRows.map Grid.ofRows
private theorem box19941_24_gram84_right_eq : splitChild? row19941Orientation.signs box19941_24_gram84_run0 0 0 1 11 (54997172498631) true = box19941_24_gram84_right := by decide +kernel

private def box19941_24_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram84_left.bind (run row19941Orientation.signs 24 0x90649062605265326351923164b061b0b68060b4869493849184908484b381b380b3b652605243b150b140b1b251b031))).map Grid.toRows)
private def box19941_24_gram85_run0 : Option (Grid 12) := box19941_24_gram85_run0Rows.map Grid.ofRows
private theorem box19941_24_gram85_run0_eq : (box19941_24_gram84_left.bind (run row19941Orientation.signs 24 0x90649062605265326351923164b061b0b68060b4869493849184908484b381b380b3b652605243b150b140b1b251b031)) = box19941_24_gram85_run0 := by decide +kernel

private theorem box19941_24_gram85_run : box19941_24_gram84_left.bind (run row19941Orientation.signs 24 0x90649062605265326351923164b061b0b68060b4869493849184908484b381b380b3b652605243b150b140b1b251b031) = box19941_24_gram85_run0 :=
  box19941_24_gram85_run0_eq

def box19941_24_gram85 : Tree 12 := .close 24 0x90649062605265326351923164b061b0b68060b4869493849184908484b381b380b3b652605243b150b140b1b251b031
private theorem box19941_24_gram85_checked : box19941_24_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram84_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram85_run (by decide +kernel)

private def box19941_24_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram84_right.bind (run row19941Orientation.signs 32 0x80949062927197617261612061b460b491842153b652605250b19781b671b251534184b064b021306120321043ba60b4918487b381b380b3b0732153605254b153b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_24_gram86_run0 : Option (Grid 12) := box19941_24_gram86_run0Rows.map Grid.ofRows
private theorem box19941_24_gram86_run0_eq : (box19941_24_gram84_right.bind (run row19941Orientation.signs 32 0x80949062927197617261612061b460b491842153b652605250b19781b671b251534184b064b021306120321043ba60b4918487b381b380b3b0732153605254b153b150b140b1b671b731b031)) = box19941_24_gram86_run0 := by decide +kernel

private def box19941_24_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram86_run0.bind (run row19941Orientation.signs 6 0x809490629271976172616120))).map Grid.toRows)
private def box19941_24_gram86_run32 : Option (Grid 12) := box19941_24_gram86_run32Rows.map Grid.ofRows
private theorem box19941_24_gram86_run32_eq : (box19941_24_gram86_run0.bind (run row19941Orientation.signs 6 0x809490629271976172616120)) = box19941_24_gram86_run32 := by decide +kernel

private theorem box19941_24_gram86_run : box19941_24_gram84_right.bind (run row19941Orientation.signs 38 0x80949062927197617261612061b460b491842153b652605250b19781b671b251534184b064b021306120321043ba60b4918487b381b380b3b0732153605254b153b150b140b1b671b731b031) = box19941_24_gram86_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x80949062927197617261612061b460b491842153b652605250b19781b671b251534184b064b021306120321043ba60b4918487b381b380b3b0732153605254b153b150b140b1b671b731b031 box19941_24_gram86_run0_eq (box19941_24_gram86_run32_eq)

def box19941_24_gram86 : Tree 12 := .close 38 0x80949062927197617261612061b460b491842153b652605250b19781b671b251534184b064b021306120321043ba60b4918487b381b380b3b0732153605254b153b150b140b1b671b731b031
private theorem box19941_24_gram86_checked : box19941_24_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram84_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram86_run (by decide +kernel)

def box19941_24_gram84 : Tree 12 := .split 16 0x904164b0612060b4918484b07183817340b187b381b3b07370b1b671b731b031 1 11 (54997172498631) box19941_24_gram85 box19941_24_gram86
private theorem box19941_24_gram84_checked : box19941_24_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram83_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram84_run box19941_24_gram84_left_eq box19941_24_gram84_right_eq box19941_24_gram85_checked box19941_24_gram86_checked

private def box19941_24_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram83_right.bind (run row19941Orientation.signs 32 0x6052654060b4b0545062b652605265326351b25164b061b0b6802130321060b48694215360526532b6716351534184b064b061b080b3605243b150b140b1b031))).map Grid.toRows)
private def box19941_24_gram87_run0 : Option (Grid 12) := box19941_24_gram87_run0Rows.map Grid.ofRows
private theorem box19941_24_gram87_run0_eq : (box19941_24_gram83_right.bind (run row19941Orientation.signs 32 0x6052654060b4b0545062b652605265326351b25164b061b0b6802130321060b48694215360526532b6716351534184b064b061b080b3605243b150b140b1b031)) = box19941_24_gram87_run0 := by decide +kernel

private theorem box19941_24_gram87_run : box19941_24_gram83_right.bind (run row19941Orientation.signs 32 0x6052654060b4b0545062b652605265326351b25164b061b0b6802130321060b48694215360526532b6716351534184b064b061b080b3605243b150b140b1b031) = box19941_24_gram87_run0 :=
  box19941_24_gram87_run0_eq

def box19941_24_gram87 : Tree 12 := .close 32 0x6052654060b4b0545062b652605265326351b25164b061b0b6802130321060b48694215360526532b6716351534184b064b061b080b3605243b150b140b1b031
private theorem box19941_24_gram87_checked : box19941_24_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram83_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram87_run (by decide +kernel)

def box19941_24_gram83 : Tree 12 := .split 2 0x43ba54b1 3 11 (-134542403338321) box19941_24_gram84 box19941_24_gram87
private theorem box19941_24_gram83_checked : box19941_24_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram82_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram83_run box19941_24_gram83_left_eq box19941_24_gram83_right_eq box19941_24_gram84_checked box19941_24_gram87_checked

private def box19941_24_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram82_right.bind (run row19941Orientation.signs 3 0xa051a1b454b1))).map Grid.toRows)
private def box19941_24_gram88_run0 : Option (Grid 12) := box19941_24_gram88_run0Rows.map Grid.ofRows
private theorem box19941_24_gram88_run0_eq : (box19941_24_gram82_right.bind (run row19941Orientation.signs 3 0xa051a1b454b1)) = box19941_24_gram88_run0 := by decide +kernel

private theorem box19941_24_gram88_run : box19941_24_gram82_right.bind (run row19941Orientation.signs 3 0xa051a1b454b1) = box19941_24_gram88_run0 :=
  box19941_24_gram88_run0_eq

private def box19941_24_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram88_run0 0 0 3 11 (-134542403338321) false).map Grid.toRows)
private def box19941_24_gram88_left : Option (Grid 12) := box19941_24_gram88_leftRows.map Grid.ofRows
private theorem box19941_24_gram88_left_eq : splitChild? row19941Orientation.signs box19941_24_gram88_run0 0 0 3 11 (-134542403338321) false = box19941_24_gram88_left := by decide +kernel

private def box19941_24_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram88_run0 0 0 3 11 (-134542403338321) true).map Grid.toRows)
private def box19941_24_gram88_right : Option (Grid 12) := box19941_24_gram88_rightRows.map Grid.ofRows
private theorem box19941_24_gram88_right_eq : splitChild? row19941Orientation.signs box19941_24_gram88_run0 0 0 3 11 (-134542403338321) true = box19941_24_gram88_right := by decide +kernel

private def box19941_24_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram88_left.bind (run row19941Orientation.signs 14 0x9041918484b08173605250b140b187b381b3b073a0b170b1b731b031))).map Grid.toRows)
private def box19941_24_gram89_run0 : Option (Grid 12) := box19941_24_gram89_run0Rows.map Grid.ofRows
private theorem box19941_24_gram89_run0_eq : (box19941_24_gram88_left.bind (run row19941Orientation.signs 14 0x9041918484b08173605250b140b187b381b3b073a0b170b1b731b031)) = box19941_24_gram89_run0 := by decide +kernel

private theorem box19941_24_gram89_run : box19941_24_gram88_left.bind (run row19941Orientation.signs 14 0x9041918484b08173605250b140b187b381b3b073a0b170b1b731b031) = box19941_24_gram89_run0 :=
  box19941_24_gram89_run0_eq

private def box19941_24_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram89_run0 0 0 4 11 (43633568092962) false).map Grid.toRows)
private def box19941_24_gram89_left : Option (Grid 12) := box19941_24_gram89_leftRows.map Grid.ofRows
private theorem box19941_24_gram89_left_eq : splitChild? row19941Orientation.signs box19941_24_gram89_run0 0 0 4 11 (43633568092962) false = box19941_24_gram89_left := by decide +kernel

private def box19941_24_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram89_run0 0 0 4 11 (43633568092962) true).map Grid.toRows)
private def box19941_24_gram89_right : Option (Grid 12) := box19941_24_gram89_rightRows.map Grid.ofRows
private theorem box19941_24_gram89_right_eq : splitChild? row19941Orientation.signs box19941_24_gram89_run0 0 0 4 11 (43633568092962) true = box19941_24_gram89_right := by decide +kernel

private def box19941_24_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram89_left.bind (run row19941Orientation.signs 26 0x60b492a1b6808694918464b184b0612061b460b480a3b671612060b4a8b3a253a3b1b67164b06120a2b5a9b4a5b4a1b4a0b460b4))).map Grid.toRows)
private def box19941_24_gram90_run0 : Option (Grid 12) := box19941_24_gram90_run0Rows.map Grid.ofRows
private theorem box19941_24_gram90_run0_eq : (box19941_24_gram89_left.bind (run row19941Orientation.signs 26 0x60b492a1b6808694918464b184b0612061b460b480a3b671612060b4a8b3a253a3b1b67164b06120a2b5a9b4a5b4a1b4a0b460b4)) = box19941_24_gram90_run0 := by decide +kernel

private theorem box19941_24_gram90_run : box19941_24_gram89_left.bind (run row19941Orientation.signs 26 0x60b492a1b6808694918464b184b0612061b460b480a3b671612060b4a8b3a253a3b1b67164b06120a2b5a9b4a5b4a1b4a0b460b4) = box19941_24_gram90_run0 :=
  box19941_24_gram90_run0_eq

private def box19941_24_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram90_run0 0 0 1 11 (54997172498631) false).map Grid.toRows)
private def box19941_24_gram90_left : Option (Grid 12) := box19941_24_gram90_leftRows.map Grid.ofRows
private theorem box19941_24_gram90_left_eq : splitChild? row19941Orientation.signs box19941_24_gram90_run0 0 0 1 11 (54997172498631) false = box19941_24_gram90_left := by decide +kernel

private def box19941_24_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram90_run0 0 0 1 11 (54997172498631) true).map Grid.toRows)
private def box19941_24_gram90_right : Option (Grid 12) := box19941_24_gram90_rightRows.map Grid.ofRows
private theorem box19941_24_gram90_right_eq : splitChild? row19941Orientation.signs box19941_24_gram90_run0 0 0 1 11 (54997172498631) true = box19941_24_gram90_right := by decide +kernel

private def box19941_24_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram90_left.bind (run row19941Orientation.signs 18 0x605260b1b680618065405062b6526052653254b163b153b160b150b140b1b251b0316120))).map Grid.toRows)
private def box19941_24_gram91_run0 : Option (Grid 12) := box19941_24_gram91_run0Rows.map Grid.ofRows
private theorem box19941_24_gram91_run0_eq : (box19941_24_gram90_left.bind (run row19941Orientation.signs 18 0x605260b1b680618065405062b6526052653254b163b153b160b150b140b1b251b0316120)) = box19941_24_gram91_run0 := by decide +kernel

private theorem box19941_24_gram91_run : box19941_24_gram90_left.bind (run row19941Orientation.signs 18 0x605260b1b680618065405062b6526052653254b163b153b160b150b140b1b251b0316120) = box19941_24_gram91_run0 :=
  box19941_24_gram91_run0_eq

def box19941_24_gram91 : Tree 12 := .close 18 0x605260b1b680618065405062b6526052653254b163b153b160b150b140b1b251b0316120
private theorem box19941_24_gram91_checked : box19941_24_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram90_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram91_run (by decide +kernel)

private def box19941_24_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram90_right.bind (run row19941Orientation.signs 32 0x8130809480a390626052a3b192b150b140b1b251a05184b0b94021303210b265a5b4a1b4a0b460b491849084a8b381b380a3b073215390626052653254b1a3b163b153b1a0b150b140b1b671b731b0316120))).map Grid.toRows)
private def box19941_24_gram92_run0 : Option (Grid 12) := box19941_24_gram92_run0Rows.map Grid.ofRows
private theorem box19941_24_gram92_run0_eq : (box19941_24_gram90_right.bind (run row19941Orientation.signs 32 0x8130809480a390626052a3b192b150b140b1b251a05184b0b94021303210b265a5b4a1b4a0b460b491849084a8b381b380a3b073215390626052653254b1a3b163b153b1a0b150b140b1b671b731b0316120)) = box19941_24_gram92_run0 := by decide +kernel

private def box19941_24_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram92_run0.bind (run row19941Orientation.signs 9 0x8130809480a390626052a3b192b150b140b1))).map Grid.toRows)
private def box19941_24_gram92_run32 : Option (Grid 12) := box19941_24_gram92_run32Rows.map Grid.ofRows
private theorem box19941_24_gram92_run32_eq : (box19941_24_gram92_run0.bind (run row19941Orientation.signs 9 0x8130809480a390626052a3b192b150b140b1)) = box19941_24_gram92_run32 := by decide +kernel

private theorem box19941_24_gram92_run : box19941_24_gram90_right.bind (run row19941Orientation.signs 41 0x8130809480a390626052a3b192b150b140b1b251a05184b0b94021303210b265a5b4a1b4a0b460b491849084a8b381b380a3b073215390626052653254b1a3b163b153b1a0b150b140b1b671b731b0316120) = box19941_24_gram92_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x8130809480a390626052a3b192b150b140b1b251a05184b0b94021303210b265a5b4a1b4a0b460b491849084a8b381b380a3b073215390626052653254b1a3b163b153b1a0b150b140b1b671b731b0316120 box19941_24_gram92_run0_eq (box19941_24_gram92_run32_eq)

def box19941_24_gram92 : Tree 12 := .close 41 0x8130809480a390626052a3b192b150b140b1b251a05184b0b94021303210b265a5b4a1b4a0b460b491849084a8b381b380a3b073215390626052653254b1a3b163b153b1a0b150b140b1b671b731b0316120
private theorem box19941_24_gram92_checked : box19941_24_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram90_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram92_run (by decide +kernel)

def box19941_24_gram90 : Tree 12 := .split 26 0x60b492a1b6808694918464b184b0612061b460b480a3b671612060b4a8b3a253a3b1b67164b06120a2b5a9b4a5b4a1b4a0b460b4 1 11 (54997172498631) box19941_24_gram91 box19941_24_gram92
private theorem box19941_24_gram90_checked : box19941_24_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram89_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram90_run box19941_24_gram90_left_eq box19941_24_gram90_right_eq box19941_24_gram91_checked box19941_24_gram92_checked

private def box19941_24_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram89_right.bind (run row19941Orientation.signs 8 0x612061b460b4b67184b064b06120a9b4))).map Grid.toRows)
private def box19941_24_gram93_run0 : Option (Grid 12) := box19941_24_gram93_run0Rows.map Grid.ofRows
private theorem box19941_24_gram93_run0_eq : (box19941_24_gram89_right.bind (run row19941Orientation.signs 8 0x612061b460b4b67184b064b06120a9b4)) = box19941_24_gram93_run0 := by decide +kernel

private theorem box19941_24_gram93_run : box19941_24_gram89_right.bind (run row19941Orientation.signs 8 0x612061b460b4b67184b064b06120a9b4) = box19941_24_gram93_run0 :=
  box19941_24_gram93_run0_eq

private def box19941_24_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram93_run0 0 0 1 11 (54997172498631) false).map Grid.toRows)
private def box19941_24_gram93_left : Option (Grid 12) := box19941_24_gram93_leftRows.map Grid.ofRows
private theorem box19941_24_gram93_left_eq : splitChild? row19941Orientation.signs box19941_24_gram93_run0 0 0 1 11 (54997172498631) false = box19941_24_gram93_left := by decide +kernel

private def box19941_24_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram93_run0 0 0 1 11 (54997172498631) true).map Grid.toRows)
private def box19941_24_gram93_right : Option (Grid 12) := box19941_24_gram93_rightRows.map Grid.ofRows
private theorem box19941_24_gram93_right_eq : splitChild? row19941Orientation.signs box19941_24_gram93_run0 0 0 1 11 (54997172498631) true = box19941_24_gram93_right := by decide +kernel

private def box19941_24_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram93_left.bind (run row19941Orientation.signs 19 0x60526540642042b5b26560b4b6526052653264b154b163b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_24_gram94_run0 : Option (Grid 12) := box19941_24_gram94_run0Rows.map Grid.ofRows
private theorem box19941_24_gram94_run0_eq : (box19941_24_gram93_left.bind (run row19941Orientation.signs 19 0x60526540642042b5b26560b4b6526052653264b154b163b153b150b140b1b671b251b731b031)) = box19941_24_gram94_run0 := by decide +kernel

private theorem box19941_24_gram94_run : box19941_24_gram93_left.bind (run row19941Orientation.signs 19 0x60526540642042b5b26560b4b6526052653264b154b163b153b150b140b1b671b251b731b031) = box19941_24_gram94_run0 :=
  box19941_24_gram94_run0_eq

def box19941_24_gram94 : Tree 12 := .close 19 0x60526540642042b5b26560b4b6526052653264b154b163b153b150b140b1b671b251b731b031
private theorem box19941_24_gram94_checked : box19941_24_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram93_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram94_run (by decide +kernel)

private def box19941_24_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram93_right.bind (run row19941Orientation.signs 32 0x9084906292b1b25184b08490b980b94021303210b26560b4807321539062605250b140b192a1b6717031a940213065206120321071baa2b5b265a5b4a1b4a0b460b49184908487b381b380b3b073215354b153b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_24_gram95_run0 : Option (Grid 12) := box19941_24_gram95_run0Rows.map Grid.ofRows
private theorem box19941_24_gram95_run0_eq : (box19941_24_gram93_right.bind (run row19941Orientation.signs 32 0x9084906292b1b25184b08490b980b94021303210b26560b4807321539062605250b140b192a1b6717031a940213065206120321071baa2b5b265a5b4a1b4a0b460b49184908487b381b380b3b073215354b153b140b1b671b251b731b031)) = box19941_24_gram95_run0 := by decide +kernel

private def box19941_24_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram95_run0.bind (run row19941Orientation.signs 15 0x9084906292b1b25184b08490b980b94021303210b26560b4807321539062))).map Grid.toRows)
private def box19941_24_gram95_run32 : Option (Grid 12) := box19941_24_gram95_run32Rows.map Grid.ofRows
private theorem box19941_24_gram95_run32_eq : (box19941_24_gram95_run0.bind (run row19941Orientation.signs 15 0x9084906292b1b25184b08490b980b94021303210b26560b4807321539062)) = box19941_24_gram95_run32 := by decide +kernel

private theorem box19941_24_gram95_run : box19941_24_gram93_right.bind (run row19941Orientation.signs 47 0x9084906292b1b25184b08490b980b94021303210b26560b4807321539062605250b140b192a1b6717031a940213065206120321071baa2b5b265a5b4a1b4a0b460b49184908487b381b380b3b073215354b153b140b1b671b251b731b031) = box19941_24_gram95_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x9084906292b1b25184b08490b980b94021303210b26560b4807321539062605250b140b192a1b6717031a940213065206120321071baa2b5b265a5b4a1b4a0b460b49184908487b381b380b3b073215354b153b140b1b671b251b731b031 box19941_24_gram95_run0_eq (box19941_24_gram95_run32_eq)

def box19941_24_gram95 : Tree 12 := .close 47 0x9084906292b1b25184b08490b980b94021303210b26560b4807321539062605250b140b192a1b6717031a940213065206120321071baa2b5b265a5b4a1b4a0b460b49184908487b381b380b3b073215354b153b140b1b671b251b731b031
private theorem box19941_24_gram95_checked : box19941_24_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram93_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram95_run (by decide +kernel)

def box19941_24_gram93 : Tree 12 := .split 8 0x612061b460b4b67184b064b06120a9b4 1 11 (54997172498631) box19941_24_gram94 box19941_24_gram95
private theorem box19941_24_gram93_checked : box19941_24_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram89_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram93_run box19941_24_gram93_left_eq box19941_24_gram93_right_eq box19941_24_gram94_checked box19941_24_gram95_checked

def box19941_24_gram89 : Tree 12 := .split 14 0x9041918484b08173605250b140b187b381b3b073a0b170b1b731b031 4 11 (43633568092962) box19941_24_gram90 box19941_24_gram93
private theorem box19941_24_gram89_checked : box19941_24_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram88_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram89_run box19941_24_gram89_left_eq box19941_24_gram89_right_eq box19941_24_gram90_checked box19941_24_gram93_checked

private def box19941_24_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram88_right.bind (run row19941Orientation.signs 23 0x6052654060b460526532635164b061b0b680869484b36052653243b1635184b064b061b04310605250b140b1b031))).map Grid.toRows)
private def box19941_24_gram96_run0 : Option (Grid 12) := box19941_24_gram96_run0Rows.map Grid.ofRows
private theorem box19941_24_gram96_run0_eq : (box19941_24_gram88_right.bind (run row19941Orientation.signs 23 0x6052654060b460526532635164b061b0b680869484b36052653243b1635184b064b061b04310605250b140b1b031)) = box19941_24_gram96_run0 := by decide +kernel

private theorem box19941_24_gram96_run : box19941_24_gram88_right.bind (run row19941Orientation.signs 23 0x6052654060b460526532635164b061b0b680869484b36052653243b1635184b064b061b04310605250b140b1b031) = box19941_24_gram96_run0 :=
  box19941_24_gram96_run0_eq

def box19941_24_gram96 : Tree 12 := .close 23 0x6052654060b460526532635164b061b0b680869484b36052653243b1635184b064b061b04310605250b140b1b031
private theorem box19941_24_gram96_checked : box19941_24_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram88_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram96_run (by decide +kernel)

def box19941_24_gram88 : Tree 12 := .split 3 0xa051a1b454b1 3 11 (-134542403338321) box19941_24_gram89 box19941_24_gram96
private theorem box19941_24_gram88_checked : box19941_24_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram82_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram88_run box19941_24_gram88_left_eq box19941_24_gram88_right_eq box19941_24_gram89_checked box19941_24_gram96_checked

def box19941_24_gram82 : Tree 12 := .split 16 0x65326320605250b1b0737081b6716571612087b3b652605250b1b251b731b031 4 11 (37951765890127) box19941_24_gram83 box19941_24_gram88
private theorem box19941_24_gram82_checked : box19941_24_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram81_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram82_run box19941_24_gram82_left_eq box19941_24_gram82_right_eq box19941_24_gram83_checked box19941_24_gram88_checked

private def box19941_24_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram81_right.bind (run row19941Orientation.signs 8 0x7183b073708181b3b652b251b731b031))).map Grid.toRows)
private def box19941_24_gram97_run0 : Option (Grid 12) := box19941_24_gram97_run0Rows.map Grid.ofRows
private theorem box19941_24_gram97_run0_eq : (box19941_24_gram81_right.bind (run row19941Orientation.signs 8 0x7183b073708181b3b652b251b731b031)) = box19941_24_gram97_run0 := by decide +kernel

private theorem box19941_24_gram97_run : box19941_24_gram81_right.bind (run row19941Orientation.signs 8 0x7183b073708181b3b652b251b731b031) = box19941_24_gram97_run0 :=
  box19941_24_gram97_run0_eq

private def box19941_24_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram97_run0 0 0 4 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram97_left : Option (Grid 12) := box19941_24_gram97_leftRows.map Grid.ofRows
private theorem box19941_24_gram97_left_eq : splitChild? row19941Orientation.signs box19941_24_gram97_run0 0 0 4 11 (37951765890127) false = box19941_24_gram97_left := by decide +kernel

private def box19941_24_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram97_run0 0 0 4 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram97_right : Option (Grid 12) := box19941_24_gram97_rightRows.map Grid.ofRows
private theorem box19941_24_gram97_right_eq : splitChild? row19941Orientation.signs box19941_24_gram97_run0 0 0 4 11 (37951765890127) true = box19941_24_gram97_right := by decide +kernel

private def box19941_24_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram97_left.bind (run row19941Orientation.signs 23 0x2153605250b1978160b49184b0735341403184b043baa8b3b7a387a3b671a341403143baa2b5a5b4a1b454b143b1))).map Grid.toRows)
private def box19941_24_gram98_run0 : Option (Grid 12) := box19941_24_gram98_run0Rows.map Grid.ofRows
private theorem box19941_24_gram98_run0_eq : (box19941_24_gram97_left.bind (run row19941Orientation.signs 23 0x2153605250b1978160b49184b0735341403184b043baa8b3b7a387a3b671a341403143baa2b5a5b4a1b454b143b1)) = box19941_24_gram98_run0 := by decide +kernel

private theorem box19941_24_gram98_run : box19941_24_gram97_left.bind (run row19941Orientation.signs 23 0x2153605250b1978160b49184b0735341403184b043baa8b3b7a387a3b671a341403143baa2b5a5b4a1b454b143b1) = box19941_24_gram98_run0 :=
  box19941_24_gram98_run0_eq

private def box19941_24_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram98_run0 0 0 1 11 (66360776904301) false).map Grid.toRows)
private def box19941_24_gram98_left : Option (Grid 12) := box19941_24_gram98_leftRows.map Grid.ofRows
private theorem box19941_24_gram98_left_eq : splitChild? row19941Orientation.signs box19941_24_gram98_run0 0 0 1 11 (66360776904301) false = box19941_24_gram98_left := by decide +kernel

private def box19941_24_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram98_run0 0 0 1 11 (66360776904301) true).map Grid.toRows)
private def box19941_24_gram98_right : Option (Grid 12) := box19941_24_gram98_rightRows.map Grid.ofRows
private theorem box19941_24_gram98_right_eq : splitChild? row19941Orientation.signs box19941_24_gram98_run0 0 0 1 11 (66360776904301) true = box19941_24_gram98_right := by decide +kernel

private def box19941_24_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram98_left.bind (run row19941Orientation.signs 32 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a3906250626052a0b150b1b051928660b4869482a3b073a25350629031403184b064b0b680321043bab6a760b48694a8b3b7a380a32153b652a0b1b671a671b251a051a3415341403184b064b0213061203210a5b4a1b460b480a32153a043b6526052653254b143b1a0b150b1b671b251b03164b02130632061203210))).map Grid.toRows)
private def box19941_24_gram99_run0 : Option (Grid 12) := box19941_24_gram99_run0Rows.map Grid.ofRows
private theorem box19941_24_gram99_run0_eq : (box19941_24_gram98_left.bind (run row19941Orientation.signs 32 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a3906250626052a0b150b1b051928660b4869482a3b073a25350629031403184b064b0b680321043bab6a760b48694a8b3b7a380a32153b652a0b1b671a671b251a051a3415341403184b064b0213061203210a5b4a1b460b480a32153a043b6526052653254b143b1a0b150b1b671b251b03164b02130632061203210)) = box19941_24_gram99_run0 := by decide +kernel

private def box19941_24_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram99_run0.bind (run row19941Orientation.signs 32 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a3906250626052a0b150b1b051928660b4869482a3b073a25350629031403184b064b0b680321043bab6a760b48694a8b3b7a380a32153b652a0b1b671))).map Grid.toRows)
private def box19941_24_gram99_run32 : Option (Grid 12) := box19941_24_gram99_run32Rows.map Grid.ofRows
private theorem box19941_24_gram99_run32_eq : (box19941_24_gram99_run0.bind (run row19941Orientation.signs 32 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a3906250626052a0b150b1b051928660b4869482a3b073a25350629031403184b064b0b680321043bab6a760b48694a8b3b7a380a32153b652a0b1b671)) = box19941_24_gram99_run32 := by decide +kernel

private def box19941_24_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram99_run32.bind (run row19941Orientation.signs 16 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940))).map Grid.toRows)
private def box19941_24_gram99_run64 : Option (Grid 12) := box19941_24_gram99_run64Rows.map Grid.ofRows
private theorem box19941_24_gram99_run64_eq : (box19941_24_gram99_run32.bind (run row19941Orientation.signs 16 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940)) = box19941_24_gram99_run64 := by decide +kernel

private theorem box19941_24_gram99_run : box19941_24_gram98_left.bind (run row19941Orientation.signs 80 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a3906250626052a0b150b1b051928660b4869482a3b073a25350629031403184b064b0b680321043bab6a760b48694a8b3b7a380a32153b652a0b1b671a671b251a051a3415341403184b064b0213061203210a5b4a1b460b480a32153a043b6526052653254b143b1a0b150b1b671b251b03164b02130632061203210) = box19941_24_gram99_run64 :=
  run_from_eq row19941Orientation.signs 32 48 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a3906250626052a0b150b1b051928660b4869482a3b073a25350629031403184b064b0b680321043bab6a760b48694a8b3b7a380a32153b652a0b1b671a671b251a051a3415341403184b064b0213061203210a5b4a1b460b480a32153a043b6526052653254b143b1a0b150b1b671b251b03164b02130632061203210 box19941_24_gram99_run0_eq (run_from_eq row19941Orientation.signs 32 16 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a3906250626052a0b150b1b051928660b4869482a3b073a25350629031403184b064b0b680321043bab6a760b48694a8b3b7a380a32153b652a0b1b671 box19941_24_gram99_run32_eq (box19941_24_gram99_run64_eq))

def box19941_24_gram99 : Tree 12 := .close 80 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a3906250626052a0b150b1b051928660b4869482a3b073a25350629031403184b064b0b680321043bab6a760b48694a8b3b7a380a32153b652a0b1b671a671b251a051a3415341403184b064b0213061203210a5b4a1b460b480a32153a043b6526052653254b143b1a0b150b1b671b251b03164b02130632061203210
private theorem box19941_24_gram99_checked : box19941_24_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram98_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram99_run (by decide +kernel)

private def box19941_24_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram98_right.bind (run row19941Orientation.signs 32 0x908480a3a0639062605292b150b1b251403184b063b0b980b680b94021306320321043bab6a763a7b26560b486949184908480a38173b0732153a051a541b341a341534190415041403184b064b0a63043bab6a79076a1b460b4a8b387b3a1b381b3a0b380a3b073a0436052653254b1a3b163b153b143b1a0b150b140b1b671a671b341b731b03164b06120))).map Grid.toRows)
private def box19941_24_gram100_run0 : Option (Grid 12) := box19941_24_gram100_run0Rows.map Grid.ofRows
private theorem box19941_24_gram100_run0_eq : (box19941_24_gram98_right.bind (run row19941Orientation.signs 32 0x908480a3a0639062605292b150b1b251403184b063b0b980b680b94021306320321043bab6a763a7b26560b486949184908480a38173b0732153a051a541b341a341534190415041403184b064b0a63043bab6a79076a1b460b4a8b387b3a1b381b3a0b380a3b073a0436052653254b1a3b163b153b143b1a0b150b140b1b671a671b341b731b03164b06120)) = box19941_24_gram100_run0 := by decide +kernel

private def box19941_24_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram100_run0.bind (run row19941Orientation.signs 32 0x908480a3a0639062605292b150b1b251403184b063b0b980b680b94021306320321043bab6a763a7b26560b486949184908480a38173b0732153a051a541b341a341534190415041403184b0))).map Grid.toRows)
private def box19941_24_gram100_run32 : Option (Grid 12) := box19941_24_gram100_run32Rows.map Grid.ofRows
private theorem box19941_24_gram100_run32_eq : (box19941_24_gram100_run0.bind (run row19941Orientation.signs 32 0x908480a3a0639062605292b150b1b251403184b063b0b980b680b94021306320321043bab6a763a7b26560b486949184908480a38173b0732153a051a541b341a341534190415041403184b0)) = box19941_24_gram100_run32 := by decide +kernel

private def box19941_24_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram100_run32.bind (run row19941Orientation.signs 6 0x908480a3a0639062605292b1))).map Grid.toRows)
private def box19941_24_gram100_run64 : Option (Grid 12) := box19941_24_gram100_run64Rows.map Grid.ofRows
private theorem box19941_24_gram100_run64_eq : (box19941_24_gram100_run32.bind (run row19941Orientation.signs 6 0x908480a3a0639062605292b1)) = box19941_24_gram100_run64 := by decide +kernel

private theorem box19941_24_gram100_run : box19941_24_gram98_right.bind (run row19941Orientation.signs 70 0x908480a3a0639062605292b150b1b251403184b063b0b980b680b94021306320321043bab6a763a7b26560b486949184908480a38173b0732153a051a541b341a341534190415041403184b064b0a63043bab6a79076a1b460b4a8b387b3a1b381b3a0b380a3b073a0436052653254b1a3b163b153b143b1a0b150b140b1b671a671b341b731b03164b06120) = box19941_24_gram100_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x908480a3a0639062605292b150b1b251403184b063b0b980b680b94021306320321043bab6a763a7b26560b486949184908480a38173b0732153a051a541b341a341534190415041403184b064b0a63043bab6a79076a1b460b4a8b387b3a1b381b3a0b380a3b073a0436052653254b1a3b163b153b143b1a0b150b140b1b671a671b341b731b03164b06120 box19941_24_gram100_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x908480a3a0639062605292b150b1b251403184b063b0b980b680b94021306320321043bab6a763a7b26560b486949184908480a38173b0732153a051a541b341a341534190415041403184b0 box19941_24_gram100_run32_eq (box19941_24_gram100_run64_eq))

def box19941_24_gram100 : Tree 12 := .close 70 0x908480a3a0639062605292b150b1b251403184b063b0b980b680b94021306320321043bab6a763a7b26560b486949184908480a38173b0732153a051a541b341a341534190415041403184b064b0a63043bab6a79076a1b460b4a8b387b3a1b381b3a0b380a3b073a0436052653254b1a3b163b153b143b1a0b150b140b1b671a671b341b731b03164b06120
private theorem box19941_24_gram100_checked : box19941_24_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram98_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram100_run (by decide +kernel)

def box19941_24_gram98 : Tree 12 := .split 23 0x2153605250b1978160b49184b0735341403184b043baa8b3b7a387a3b671a341403143baa2b5a5b4a1b454b143b1 1 11 (66360776904301) box19941_24_gram99 box19941_24_gram100
private theorem box19941_24_gram98_checked : box19941_24_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram97_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram98_run box19941_24_gram98_left_eq box19941_24_gram98_right_eq box19941_24_gram99_checked box19941_24_gram100_checked

private def box19941_24_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram97_right.bind (run row19941Orientation.signs 5 0xa05184b043baa1b440b1))).map Grid.toRows)
private def box19941_24_gram101_run0 : Option (Grid 12) := box19941_24_gram101_run0Rows.map Grid.ofRows
private theorem box19941_24_gram101_run0_eq : (box19941_24_gram97_right.bind (run row19941Orientation.signs 5 0xa05184b043baa1b440b1)) = box19941_24_gram101_run0 := by decide +kernel

private theorem box19941_24_gram101_run : box19941_24_gram97_right.bind (run row19941Orientation.signs 5 0xa05184b043baa1b440b1) = box19941_24_gram101_run0 :=
  box19941_24_gram101_run0_eq

private def box19941_24_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram101_run0 0 0 1 11 (66360776904301) false).map Grid.toRows)
private def box19941_24_gram101_left : Option (Grid 12) := box19941_24_gram101_leftRows.map Grid.ofRows
private theorem box19941_24_gram101_left_eq : splitChild? row19941Orientation.signs box19941_24_gram101_run0 0 0 1 11 (66360776904301) false = box19941_24_gram101_left := by decide +kernel

private def box19941_24_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram101_run0 0 0 1 11 (66360776904301) true).map Grid.toRows)
private def box19941_24_gram101_right : Option (Grid 12) := box19941_24_gram101_rightRows.map Grid.ofRows
private theorem box19941_24_gram101_right_eq : splitChild? row19941Orientation.signs box19941_24_gram101_run0 0 0 1 11 (66360776904301) true = box19941_24_gram101_right := by decide +kernel

private def box19941_24_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram101_left.bind (run row19941Orientation.signs 23 0x90416120b6a7918484b0a630632080a36052a0516520a5b4a0b460b4a8b354b1a3b1a0b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_24_gram102_run0 : Option (Grid 12) := box19941_24_gram102_run0Rows.map Grid.ofRows
private theorem box19941_24_gram102_run0_eq : (box19941_24_gram101_left.bind (run row19941Orientation.signs 23 0x90416120b6a7918484b0a630632080a36052a0516520a5b4a0b460b4a8b354b1a3b1a0b150b140b1b671b731b031)) = box19941_24_gram102_run0 := by decide +kernel

private theorem box19941_24_gram102_run : box19941_24_gram101_left.bind (run row19941Orientation.signs 23 0x90416120b6a7918484b0a630632080a36052a0516520a5b4a0b460b4a8b354b1a3b1a0b150b140b1b671b731b031) = box19941_24_gram102_run0 :=
  box19941_24_gram102_run0_eq

private def box19941_24_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram102_run0 0 0 3 11 (-134542403338321) false).map Grid.toRows)
private def box19941_24_gram102_left : Option (Grid 12) := box19941_24_gram102_leftRows.map Grid.ofRows
private theorem box19941_24_gram102_left_eq : splitChild? row19941Orientation.signs box19941_24_gram102_run0 0 0 3 11 (-134542403338321) false = box19941_24_gram102_left := by decide +kernel

private def box19941_24_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram102_run0 0 0 3 11 (-134542403338321) true).map Grid.toRows)
private def box19941_24_gram102_right : Option (Grid 12) := box19941_24_gram102_rightRows.map Grid.ofRows
private theorem box19941_24_gram102_right_eq : splitChild? row19941Orientation.signs box19941_24_gram102_run0 0 0 3 11 (-134542403338321) true = box19941_24_gram102_right := by decide +kernel

private def box19941_24_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram102_left.bind (run row19941Orientation.signs 28 0x809480739062605292b150b140b1b25184b0b940213032109076b26560b49184908487b381b380b370b3b073215364b153b1b671b731b031))).map Grid.toRows)
private def box19941_24_gram103_run0 : Option (Grid 12) := box19941_24_gram103_run0Rows.map Grid.ofRows
private theorem box19941_24_gram103_run0_eq : (box19941_24_gram102_left.bind (run row19941Orientation.signs 28 0x809480739062605292b150b140b1b25184b0b940213032109076b26560b49184908487b381b380b370b3b073215364b153b1b671b731b031)) = box19941_24_gram103_run0 := by decide +kernel

private theorem box19941_24_gram103_run : box19941_24_gram102_left.bind (run row19941Orientation.signs 28 0x809480739062605292b150b140b1b25184b0b940213032109076b26560b49184908487b381b380b370b3b073215364b153b1b671b731b031) = box19941_24_gram103_run0 :=
  box19941_24_gram103_run0_eq

def box19941_24_gram103 : Tree 12 := .close 28 0x809480739062605292b150b140b1b25184b0b940213032109076b26560b49184908487b381b380b370b3b073215364b153b1b671b731b031
private theorem box19941_24_gram103_checked : box19941_24_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram102_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram103_run (by decide +kernel)

private def box19941_24_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram102_right.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b6807260b6a761b460b48694918470b380a39781a05184b064b0b680a630b6a78694918480a371838173605250b140b184b064b0a63060b4a8b387b381b380a3b073a3b1))).map Grid.toRows)
private def box19941_24_gram104_run0 : Option (Grid 12) := box19941_24_gram104_run0Rows.map Grid.ofRows
private theorem box19941_24_gram104_run0_eq : (box19941_24_gram102_right.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b6807260b6a761b460b48694918470b380a39781a05184b064b0b680a630b6a78694918480a371838173605250b140b184b064b0a63060b4a8b387b381b380a3b073a3b1)) = box19941_24_gram104_run0 := by decide +kernel

private def box19941_24_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram104_run0.bind (run row19941Orientation.signs 8 0x8094906292719761726161b0b6807260))).map Grid.toRows)
private def box19941_24_gram104_run32 : Option (Grid 12) := box19941_24_gram104_run32Rows.map Grid.ofRows
private theorem box19941_24_gram104_run32_eq : (box19941_24_gram104_run0.bind (run row19941Orientation.signs 8 0x8094906292719761726161b0b6807260)) = box19941_24_gram104_run32 := by decide +kernel

private theorem box19941_24_gram104_run : box19941_24_gram102_right.bind (run row19941Orientation.signs 40 0x8094906292719761726161b0b6807260b6a761b460b48694918470b380a39781a05184b064b0b680a630b6a78694918480a371838173605250b140b184b064b0a63060b4a8b387b381b380a3b073a3b1) = box19941_24_gram104_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x8094906292719761726161b0b6807260b6a761b460b48694918470b380a39781a05184b064b0b680a630b6a78694918480a371838173605250b140b184b064b0a63060b4a8b387b381b380a3b073a3b1 box19941_24_gram104_run0_eq (box19941_24_gram104_run32_eq)

def box19941_24_gram104 : Tree 12 := .close 40 0x8094906292719761726161b0b6807260b6a761b460b48694918470b380a39781a05184b064b0b680a630b6a78694918480a371838173605250b140b184b064b0a63060b4a8b387b381b380a3b073a3b1
private theorem box19941_24_gram104_checked : box19941_24_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram102_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram104_run (by decide +kernel)

def box19941_24_gram102 : Tree 12 := .split 23 0x90416120b6a7918484b0a630632080a36052a0516520a5b4a0b460b4a8b354b1a3b1a0b150b140b1b671b731b031 3 11 (-134542403338321) box19941_24_gram103 box19941_24_gram104
private theorem box19941_24_gram102_checked : box19941_24_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram101_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram102_run box19941_24_gram102_left_eq box19941_24_gram102_right_eq box19941_24_gram103_checked box19941_24_gram104_checked

private def box19941_24_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram101_right.bind (run row19941Orientation.signs 32 0x80949062927197617261903184b0612061b460b4918471838073725321536052653250b140b19781b671753184b064b02130632061203210918487b381b380b370b3b0732153605253b150b140b1b671b341b731b031))).map Grid.toRows)
private def box19941_24_gram105_run0 : Option (Grid 12) := box19941_24_gram105_run0Rows.map Grid.ofRows
private theorem box19941_24_gram105_run0_eq : (box19941_24_gram101_right.bind (run row19941Orientation.signs 32 0x80949062927197617261903184b0612061b460b4918471838073725321536052653250b140b19781b671753184b064b02130632061203210918487b381b380b370b3b0732153605253b150b140b1b671b341b731b031)) = box19941_24_gram105_run0 := by decide +kernel

private def box19941_24_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram105_run0.bind (run row19941Orientation.signs 11 0x80949062927197617261903184b0612061b460b49184))).map Grid.toRows)
private def box19941_24_gram105_run32 : Option (Grid 12) := box19941_24_gram105_run32Rows.map Grid.ofRows
private theorem box19941_24_gram105_run32_eq : (box19941_24_gram105_run0.bind (run row19941Orientation.signs 11 0x80949062927197617261903184b0612061b460b49184)) = box19941_24_gram105_run32 := by decide +kernel

private theorem box19941_24_gram105_run : box19941_24_gram101_right.bind (run row19941Orientation.signs 43 0x80949062927197617261903184b0612061b460b4918471838073725321536052653250b140b19781b671753184b064b02130632061203210918487b381b380b370b3b0732153605253b150b140b1b671b341b731b031) = box19941_24_gram105_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x80949062927197617261903184b0612061b460b4918471838073725321536052653250b140b19781b671753184b064b02130632061203210918487b381b380b370b3b0732153605253b150b140b1b671b341b731b031 box19941_24_gram105_run0_eq (box19941_24_gram105_run32_eq)

def box19941_24_gram105 : Tree 12 := .close 43 0x80949062927197617261903184b0612061b460b4918471838073725321536052653250b140b19781b671753184b064b02130632061203210918487b381b380b370b3b0732153605253b150b140b1b671b341b731b031
private theorem box19941_24_gram105_checked : box19941_24_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram101_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram105_run (by decide +kernel)

def box19941_24_gram101 : Tree 12 := .split 5 0xa05184b043baa1b440b1 1 11 (66360776904301) box19941_24_gram102 box19941_24_gram105
private theorem box19941_24_gram101_checked : box19941_24_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram97_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram101_run box19941_24_gram101_left_eq box19941_24_gram101_right_eq box19941_24_gram102_checked box19941_24_gram105_checked

def box19941_24_gram97 : Tree 12 := .split 8 0x7183b073708181b3b652b251b731b031 4 11 (37951765890127) box19941_24_gram98 box19941_24_gram101
private theorem box19941_24_gram97_checked : box19941_24_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram81_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram97_run box19941_24_gram97_left_eq box19941_24_gram97_right_eq box19941_24_gram98_checked box19941_24_gram101_checked

def box19941_24_gram81 : Tree 12 := .split 6 0xb07370817183817387b381b3 1 11 (60678974701466) box19941_24_gram82 box19941_24_gram97
theorem box19941_24_gram81_checked : box19941_24_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram80_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram81_run box19941_24_gram81_left_eq box19941_24_gram81_right_eq box19941_24_gram82_checked box19941_24_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
