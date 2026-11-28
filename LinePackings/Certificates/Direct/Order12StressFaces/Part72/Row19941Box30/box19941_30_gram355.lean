module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram354_left.bind (run row19941Orientation.signs 8 0x63b865716153708187b381b3b671b731))).map Grid.toRows)
private def box19941_30_gram355_run0 : Option (Grid 12) := box19941_30_gram355_run0Rows.map Grid.ofRows
private theorem box19941_30_gram355_run0_eq : (box19941_30_gram354_left.bind (run row19941Orientation.signs 8 0x63b865716153708187b381b3b671b731)) = box19941_30_gram355_run0 := by decide +kernel

private theorem box19941_30_gram355_run : box19941_30_gram354_left.bind (run row19941Orientation.signs 8 0x63b865716153708187b381b3b671b731) = box19941_30_gram355_run0 :=
  box19941_30_gram355_run0_eq

private def box19941_30_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram355_run0 0 0 4 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram355_left : Option (Grid 12) := box19941_30_gram355_leftRows.map Grid.ofRows
private theorem box19941_30_gram355_left_eq : splitChild? row19941Orientation.signs box19941_30_gram355_run0 0 0 4 11 (63558453405296) false = box19941_30_gram355_left := by decide +kernel

private def box19941_30_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram355_run0 0 0 4 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram355_right : Option (Grid 12) := box19941_30_gram355_rightRows.map Grid.ofRows
private theorem box19941_30_gram355_right_eq : splitChild? row19941Orientation.signs box19941_30_gram355_run0 0 0 4 11 (63558453405296) true = box19941_30_gram355_right := by decide +kernel

private def box19941_30_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram355_left.bind (run row19941Orientation.signs 19 0xb6a7a6306320b0736052653253415041403143baa051b341a34175ba43baa5b4a1b454b143b1))).map Grid.toRows)
private def box19941_30_gram356_run0 : Option (Grid 12) := box19941_30_gram356_run0Rows.map Grid.ofRows
private theorem box19941_30_gram356_run0_eq : (box19941_30_gram355_left.bind (run row19941Orientation.signs 19 0xb6a7a6306320b0736052653253415041403143baa051b341a34175ba43baa5b4a1b454b143b1)) = box19941_30_gram356_run0 := by decide +kernel

private theorem box19941_30_gram356_run : box19941_30_gram355_left.bind (run row19941Orientation.signs 19 0xb6a7a6306320b0736052653253415041403143baa051b341a34175ba43baa5b4a1b454b143b1) = box19941_30_gram356_run0 :=
  box19941_30_gram356_run0_eq

private def box19941_30_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram356_run0 0 0 1 11 (91626854615041) false).map Grid.toRows)
private def box19941_30_gram356_left : Option (Grid 12) := box19941_30_gram356_leftRows.map Grid.ofRows
private theorem box19941_30_gram356_left_eq : splitChild? row19941Orientation.signs box19941_30_gram356_run0 0 0 1 11 (91626854615041) false = box19941_30_gram356_left := by decide +kernel

private def box19941_30_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram356_run0 0 0 1 11 (91626854615041) true).map Grid.toRows)
private def box19941_30_gram356_right : Option (Grid 12) := box19941_30_gram356_rightRows.map Grid.ofRows
private theorem box19941_30_gram356_right_eq : splitChild? row19941Orientation.signs box19941_30_gram356_run0 0 0 1 11 (91626854615041) true = box19941_30_gram356_right := by decide +kernel

private def box19941_30_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram356_left.bind (run row19941Orientation.signs 32 0x403164b043bab6a721539781b3419041a63021303210a0b460b4918480732153605250b1b6715341403184b064b021306120321043bab6a760b487b3b0a381738073a051b341a341a63021306320321043ba71bab6a7a5b4a1b487b370b32153605254b143b150b1b671b051b341b73164b0))).map Grid.toRows)
private def box19941_30_gram357_run0 : Option (Grid 12) := box19941_30_gram357_run0Rows.map Grid.ofRows
private theorem box19941_30_gram357_run0_eq : (box19941_30_gram356_left.bind (run row19941Orientation.signs 32 0x403164b043bab6a721539781b3419041a63021303210a0b460b4918480732153605250b1b6715341403184b064b021306120321043bab6a760b487b3b0a381738073a051b341a341a63021306320321043ba71bab6a7a5b4a1b487b370b32153605254b143b150b1b671b051b341b73164b0)) = box19941_30_gram357_run0 := by decide +kernel

private def box19941_30_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram357_run0.bind (run row19941Orientation.signs 25 0x403164b043bab6a721539781b3419041a63021303210a0b460b4918480732153605250b1b6715341403184b064b021306120))).map Grid.toRows)
private def box19941_30_gram357_run32 : Option (Grid 12) := box19941_30_gram357_run32Rows.map Grid.ofRows
private theorem box19941_30_gram357_run32_eq : (box19941_30_gram357_run0.bind (run row19941Orientation.signs 25 0x403164b043bab6a721539781b3419041a63021303210a0b460b4918480732153605250b1b6715341403184b064b021306120)) = box19941_30_gram357_run32 := by decide +kernel

private theorem box19941_30_gram357_run : box19941_30_gram356_left.bind (run row19941Orientation.signs 57 0x403164b043bab6a721539781b3419041a63021303210a0b460b4918480732153605250b1b6715341403184b064b021306120321043bab6a760b487b3b0a381738073a051b341a341a63021306320321043ba71bab6a7a5b4a1b487b370b32153605254b143b150b1b671b051b341b73164b0) = box19941_30_gram357_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x403164b043bab6a721539781b3419041a63021303210a0b460b4918480732153605250b1b6715341403184b064b021306120321043bab6a760b487b3b0a381738073a051b341a341a63021306320321043ba71bab6a7a5b4a1b487b370b32153605254b143b150b1b671b051b341b73164b0 box19941_30_gram357_run0_eq (box19941_30_gram357_run32_eq)

private def box19941_30_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram357_run32 0 0 4 11 (57944773163347) false).map Grid.toRows)
private def box19941_30_gram357_left : Option (Grid 12) := box19941_30_gram357_leftRows.map Grid.ofRows
private theorem box19941_30_gram357_left_eq : splitChild? row19941Orientation.signs box19941_30_gram357_run32 0 0 4 11 (57944773163347) false = box19941_30_gram357_left := by decide +kernel

private def box19941_30_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram357_run32 0 0 4 11 (57944773163347) true).map Grid.toRows)
private def box19941_30_gram357_right : Option (Grid 12) := box19941_30_gram357_rightRows.map Grid.ofRows
private theorem box19941_30_gram357_right_eq : splitChild? row19941Orientation.signs box19941_30_gram357_run32 0 0 4 11 (57944773163347) true = box19941_30_gram357_right := by decide +kernel

private def box19941_30_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram357_left.bind (run row19941Orientation.signs 32 0x809480a39062605250b1403184b092a060b49084a8b3b0a380a3a253906243a1b67192719761a051a34171baa9b4a5b4a1b461b460b49184a8b381b3725354b1b34184b061203210))).map Grid.toRows)
private def box19941_30_gram358_run0 : Option (Grid 12) := box19941_30_gram358_run0Rows.map Grid.ofRows
private theorem box19941_30_gram358_run0_eq : (box19941_30_gram357_left.bind (run row19941Orientation.signs 32 0x809480a39062605250b1403184b092a060b49084a8b3b0a380a3a253906243a1b67192719761a051a34171baa9b4a5b4a1b461b460b49184a8b381b3725354b1b34184b061203210)) = box19941_30_gram358_run0 := by decide +kernel

private def box19941_30_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram358_run0.bind (run row19941Orientation.signs 4 0x809480a390626052))).map Grid.toRows)
private def box19941_30_gram358_run32 : Option (Grid 12) := box19941_30_gram358_run32Rows.map Grid.ofRows
private theorem box19941_30_gram358_run32_eq : (box19941_30_gram358_run0.bind (run row19941Orientation.signs 4 0x809480a390626052)) = box19941_30_gram358_run32 := by decide +kernel

private theorem box19941_30_gram358_run : box19941_30_gram357_left.bind (run row19941Orientation.signs 36 0x809480a39062605250b1403184b092a060b49084a8b3b0a380a3a253906243a1b67192719761a051a34171baa9b4a5b4a1b461b460b49184a8b381b3725354b1b34184b061203210) = box19941_30_gram358_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x809480a39062605250b1403184b092a060b49084a8b3b0a380a3a253906243a1b67192719761a051a34171baa9b4a5b4a1b461b460b49184a8b381b3725354b1b34184b061203210 box19941_30_gram358_run0_eq (box19941_30_gram358_run32_eq)

def box19941_30_gram358 : Tree 12 := .close 36 0x809480a39062605250b1403184b092a060b49084a8b3b0a380a3a253906243a1b67192719761a051a34171baa9b4a5b4a1b461b460b49184a8b381b3725354b1b34184b061203210
private theorem box19941_30_gram358_checked : box19941_30_gram358.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram357_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram358_run (by decide +kernel)

private def box19941_30_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram357_right.bind (run row19941Orientation.signs 32 0xb84184b08490813040988094b054b0a381738073906250626052653263b150b1a051403184b092a0a9406120321043ba60b4908487b3b0a38073a25321539062605250b1b67192719761a051b341a34153415041403184b021306120321043ba71baa9b4a5b4a1b461b460b4918487b381b3b0a37253215354b1b34184b021303210))).map Grid.toRows)
private def box19941_30_gram359_run0 : Option (Grid 12) := box19941_30_gram359_run0Rows.map Grid.ofRows
private theorem box19941_30_gram359_run0_eq : (box19941_30_gram357_right.bind (run row19941Orientation.signs 32 0xb84184b08490813040988094b054b0a381738073906250626052653263b150b1a051403184b092a0a9406120321043ba60b4908487b3b0a38073a25321539062605250b1b67192719761a051b341a34153415041403184b021306120321043ba71baa9b4a5b4a1b461b460b4918487b381b3b0a37253215354b1b34184b021303210)) = box19941_30_gram359_run0 := by decide +kernel

private def box19941_30_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram359_run0.bind (run row19941Orientation.signs 32 0xb84184b08490813040988094b054b0a381738073906250626052653263b150b1a051403184b092a0a9406120321043ba60b4908487b3b0a38073a253215390626052))).map Grid.toRows)
private def box19941_30_gram359_run32 : Option (Grid 12) := box19941_30_gram359_run32Rows.map Grid.ofRows
private theorem box19941_30_gram359_run32_eq : (box19941_30_gram359_run0.bind (run row19941Orientation.signs 32 0xb84184b08490813040988094b054b0a381738073906250626052653263b150b1a051403184b092a0a9406120321043ba60b4908487b3b0a38073a253215390626052)) = box19941_30_gram359_run32 := by decide +kernel

private def box19941_30_gram359_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram359_run32.bind (run row19941Orientation.signs 1 0xb841))).map Grid.toRows)
private def box19941_30_gram359_run64 : Option (Grid 12) := box19941_30_gram359_run64Rows.map Grid.ofRows
private theorem box19941_30_gram359_run64_eq : (box19941_30_gram359_run32.bind (run row19941Orientation.signs 1 0xb841)) = box19941_30_gram359_run64 := by decide +kernel

private theorem box19941_30_gram359_run : box19941_30_gram357_right.bind (run row19941Orientation.signs 65 0xb84184b08490813040988094b054b0a381738073906250626052653263b150b1a051403184b092a0a9406120321043ba60b4908487b3b0a38073a25321539062605250b1b67192719761a051b341a34153415041403184b021306120321043ba71baa9b4a5b4a1b461b460b4918487b381b3b0a37253215354b1b34184b021303210) = box19941_30_gram359_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0xb84184b08490813040988094b054b0a381738073906250626052653263b150b1a051403184b092a0a9406120321043ba60b4908487b3b0a38073a25321539062605250b1b67192719761a051b341a34153415041403184b021306120321043ba71baa9b4a5b4a1b461b460b4918487b381b3b0a37253215354b1b34184b021303210 box19941_30_gram359_run0_eq (run_from_eq row19941Orientation.signs 32 1 0xb84184b08490813040988094b054b0a381738073906250626052653263b150b1a051403184b092a0a9406120321043ba60b4908487b3b0a38073a253215390626052 box19941_30_gram359_run32_eq (box19941_30_gram359_run64_eq))

def box19941_30_gram359 : Tree 12 := .close 65 0xb84184b08490813040988094b054b0a381738073906250626052653263b150b1a051403184b092a0a9406120321043ba60b4908487b3b0a38073a25321539062605250b1b67192719761a051b341a34153415041403184b021306120321043ba71baa9b4a5b4a1b461b460b4918487b381b3b0a37253215354b1b34184b021303210
private theorem box19941_30_gram359_checked : box19941_30_gram359.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram357_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram359_run (by decide +kernel)

def box19941_30_gram357 : Tree 12 := .split 57 0x403164b043bab6a721539781b3419041a63021303210a0b460b4918480732153605250b1b6715341403184b064b021306120321043bab6a760b487b3b0a381738073a051b341a341a63021306320321043ba71bab6a7a5b4a1b487b370b32153605254b143b150b1b671b051b341b73164b0 4 11 (57944773163347) box19941_30_gram358 box19941_30_gram359
private theorem box19941_30_gram357_checked : box19941_30_gram357.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram356_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram357_run box19941_30_gram357_left_eq box19941_30_gram357_right_eq box19941_30_gram358_checked box19941_30_gram359_checked

private def box19941_30_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram356_right.bind (run row19941Orientation.signs 32 0x809484b380a3a063a6539062653292b1b9819031403163b021306320321043ba93b8b6a721b560b49184b974a8b384b381b3a6537453b25360526532a5b164b154b1a3b153b143b1a0b150b1b671b341b731b231b0316120))).map Grid.toRows)
private def box19941_30_gram360_run0 : Option (Grid 12) := box19941_30_gram360_run0Rows.map Grid.ofRows
private theorem box19941_30_gram360_run0_eq : (box19941_30_gram356_right.bind (run row19941Orientation.signs 32 0x809484b380a3a063a6539062653292b1b9819031403163b021306320321043ba93b8b6a721b560b49184b974a8b384b381b3a6537453b25360526532a5b164b154b1a3b153b143b1a0b150b1b671b341b731b231b0316120)) = box19941_30_gram360_run0 := by decide +kernel

private def box19941_30_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram360_run0.bind (run row19941Orientation.signs 12 0x809484b380a3a063a6539062653292b1b9819031403163b0))).map Grid.toRows)
private def box19941_30_gram360_run32 : Option (Grid 12) := box19941_30_gram360_run32Rows.map Grid.ofRows
private theorem box19941_30_gram360_run32_eq : (box19941_30_gram360_run0.bind (run row19941Orientation.signs 12 0x809484b380a3a063a6539062653292b1b9819031403163b0)) = box19941_30_gram360_run32 := by decide +kernel

private theorem box19941_30_gram360_run : box19941_30_gram356_right.bind (run row19941Orientation.signs 44 0x809484b380a3a063a6539062653292b1b9819031403163b021306320321043ba93b8b6a721b560b49184b974a8b384b381b3a6537453b25360526532a5b164b154b1a3b153b143b1a0b150b1b671b341b731b231b0316120) = box19941_30_gram360_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x809484b380a3a063a6539062653292b1b9819031403163b021306320321043ba93b8b6a721b560b49184b974a8b384b381b3a6537453b25360526532a5b164b154b1a3b153b143b1a0b150b1b671b341b731b231b0316120 box19941_30_gram360_run0_eq (box19941_30_gram360_run32_eq)

def box19941_30_gram360 : Tree 12 := .close 44 0x809484b380a3a063a6539062653292b1b9819031403163b021306320321043ba93b8b6a721b560b49184b974a8b384b381b3a6537453b25360526532a5b164b154b1a3b153b143b1a0b150b1b671b341b731b231b0316120
private theorem box19941_30_gram360_checked : box19941_30_gram360.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram356_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram360_run (by decide +kernel)

def box19941_30_gram356 : Tree 12 := .split 19 0xb6a7a6306320b0736052653253415041403143baa051b341a34175ba43baa5b4a1b454b143b1 1 11 (91626854615041) box19941_30_gram357 box19941_30_gram360
private theorem box19941_30_gram356_checked : box19941_30_gram356.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram355_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram356_run box19941_30_gram356_left_eq box19941_30_gram356_right_eq box19941_30_gram357_checked box19941_30_gram360_checked

private def box19941_30_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram355_right.bind (run row19941Orientation.signs 32 0xb6a760b4a67464b1b6a761b4a67464b1b671b6a7a67464b1b6a7a67464b1612080736052653263b8b6a7b6716120617587b3b073605250b1a671b3417031403175ba74ba43ba71baa5b4a1b4b07354b143b1))).map Grid.toRows)
private def box19941_30_gram361_run0 : Option (Grid 12) := box19941_30_gram361_run0Rows.map Grid.ofRows
private theorem box19941_30_gram361_run0_eq : (box19941_30_gram355_right.bind (run row19941Orientation.signs 32 0xb6a760b4a67464b1b6a761b4a67464b1b671b6a7a67464b1b6a7a67464b1612080736052653263b8b6a7b6716120617587b3b073605250b1a671b3417031403175ba74ba43ba71baa5b4a1b4b07354b143b1)) = box19941_30_gram361_run0 := by decide +kernel

private def box19941_30_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram361_run0.bind (run row19941Orientation.signs 9 0xb6a760b4a67464b1b6a761b4a67464b1b671))).map Grid.toRows)
private def box19941_30_gram361_run32 : Option (Grid 12) := box19941_30_gram361_run32Rows.map Grid.ofRows
private theorem box19941_30_gram361_run32_eq : (box19941_30_gram361_run0.bind (run row19941Orientation.signs 9 0xb6a760b4a67464b1b6a761b4a67464b1b671)) = box19941_30_gram361_run32 := by decide +kernel

private theorem box19941_30_gram361_run : box19941_30_gram355_right.bind (run row19941Orientation.signs 41 0xb6a760b4a67464b1b6a761b4a67464b1b671b6a7a67464b1b6a7a67464b1612080736052653263b8b6a7b6716120617587b3b073605250b1a671b3417031403175ba74ba43ba71baa5b4a1b4b07354b143b1) = box19941_30_gram361_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb6a760b4a67464b1b6a761b4a67464b1b671b6a7a67464b1b6a7a67464b1612080736052653263b8b6a7b6716120617587b3b073605250b1a671b3417031403175ba74ba43ba71baa5b4a1b4b07354b143b1 box19941_30_gram361_run0_eq (box19941_30_gram361_run32_eq)

private def box19941_30_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram361_run32 0 0 1 11 (91626854615041) false).map Grid.toRows)
private def box19941_30_gram361_left : Option (Grid 12) := box19941_30_gram361_leftRows.map Grid.ofRows
private theorem box19941_30_gram361_left_eq : splitChild? row19941Orientation.signs box19941_30_gram361_run32 0 0 1 11 (91626854615041) false = box19941_30_gram361_left := by decide +kernel

private def box19941_30_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram361_run32 0 0 1 11 (91626854615041) true).map Grid.toRows)
private def box19941_30_gram361_right : Option (Grid 12) := box19941_30_gram361_rightRows.map Grid.ofRows
private theorem box19941_30_gram361_right_eq : splitChild? row19941Orientation.signs box19941_30_gram361_run32 0 0 1 11 (91626854615041) true = box19941_30_gram361_right := by decide +kernel

private def box19941_30_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram361_left.bind (run row19941Orientation.signs 32 0x31909130931093b891b4906292319031b980b94093b891b46094906292319031b980b9402130321093b891b4906292b1b980b9402153906292b1b9803210b26560b491749062653263b192b19081b6719761b98061b49174906264b192b19761b2519041612061b460b4917480732153605264b150b140b19781b671534121306120321043bab6a7b26561b460b49184b974a67487b381b38173b07364b1b671b34184b0612074ba71baa1b461b460b470b3605264b154b143b150b140b1b671b051b7316120))).map Grid.toRows)
private def box19941_30_gram362_run0 : Option (Grid 12) := box19941_30_gram362_run0Rows.map Grid.ofRows
private theorem box19941_30_gram362_run0_eq : (box19941_30_gram361_left.bind (run row19941Orientation.signs 32 0x31909130931093b891b4906292319031b980b94093b891b46094906292319031b980b9402130321093b891b4906292b1b980b9402153906292b1b9803210b26560b491749062653263b192b19081b6719761b98061b49174906264b192b19761b2519041612061b460b4917480732153605264b150b140b19781b671534121306120321043bab6a7b26561b460b49184b974a67487b381b38173b07364b1b671b34184b0612074ba71baa1b461b460b470b3605264b154b143b150b140b1b671b051b7316120)) = box19941_30_gram362_run0 := by decide +kernel

private def box19941_30_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram362_run0.bind (run row19941Orientation.signs 32 0x31909130931093b891b4906292319031b980b94093b891b46094906292319031b980b9402130321093b891b4906292b1b980b9402153906292b1b9803210b26560b491749062653263b192b19081b6719761b98061b49174906264b192b19761b2519041612061b460b4917480732153605264b150b140b19781b671534121306120321043ba))).map Grid.toRows)
private def box19941_30_gram362_run32 : Option (Grid 12) := box19941_30_gram362_run32Rows.map Grid.ofRows
private theorem box19941_30_gram362_run32_eq : (box19941_30_gram362_run0.bind (run row19941Orientation.signs 32 0x31909130931093b891b4906292319031b980b94093b891b46094906292319031b980b9402130321093b891b4906292b1b980b9402153906292b1b9803210b26560b491749062653263b192b19081b6719761b98061b49174906264b192b19761b2519041612061b460b4917480732153605264b150b140b19781b671534121306120321043ba)) = box19941_30_gram362_run32 := by decide +kernel

private def box19941_30_gram362_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram362_run32.bind (run row19941Orientation.signs 32 0x31909130931093b891b4906292319031b980b94093b891b46094906292319031b980b9402130321093b891b4906292b1b980b9402153906292b1b9803210b26560b491749062))).map Grid.toRows)
private def box19941_30_gram362_run64 : Option (Grid 12) := box19941_30_gram362_run64Rows.map Grid.ofRows
private theorem box19941_30_gram362_run64_eq : (box19941_30_gram362_run32.bind (run row19941Orientation.signs 32 0x31909130931093b891b4906292319031b980b94093b891b46094906292319031b980b9402130321093b891b4906292b1b980b9402153906292b1b9803210b26560b491749062)) = box19941_30_gram362_run64 := by decide +kernel

private def box19941_30_gram362_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram362_run64.bind (run row19941Orientation.signs 3 0x319091309310))).map Grid.toRows)
private def box19941_30_gram362_run96 : Option (Grid 12) := box19941_30_gram362_run96Rows.map Grid.ofRows
private theorem box19941_30_gram362_run96_eq : (box19941_30_gram362_run64.bind (run row19941Orientation.signs 3 0x319091309310)) = box19941_30_gram362_run96 := by decide +kernel

private theorem box19941_30_gram362_run : box19941_30_gram361_left.bind (run row19941Orientation.signs 99 0x31909130931093b891b4906292319031b980b94093b891b46094906292319031b980b9402130321093b891b4906292b1b980b9402153906292b1b9803210b26560b491749062653263b192b19081b6719761b98061b49174906264b192b19761b2519041612061b460b4917480732153605264b150b140b19781b671534121306120321043bab6a7b26561b460b49184b974a67487b381b38173b07364b1b671b34184b0612074ba71baa1b461b460b470b3605264b154b143b150b140b1b671b051b7316120) = box19941_30_gram362_run96 :=
  run_from_eq row19941Orientation.signs 32 67 0x31909130931093b891b4906292319031b980b94093b891b46094906292319031b980b9402130321093b891b4906292b1b980b9402153906292b1b9803210b26560b491749062653263b192b19081b6719761b98061b49174906264b192b19761b2519041612061b460b4917480732153605264b150b140b19781b671534121306120321043bab6a7b26561b460b49184b974a67487b381b38173b07364b1b671b34184b0612074ba71baa1b461b460b470b3605264b154b143b150b140b1b671b051b7316120 box19941_30_gram362_run0_eq (run_from_eq row19941Orientation.signs 32 35 0x31909130931093b891b4906292319031b980b94093b891b46094906292319031b980b9402130321093b891b4906292b1b980b9402153906292b1b9803210b26560b491749062653263b192b19081b6719761b98061b49174906264b192b19761b2519041612061b460b4917480732153605264b150b140b19781b671534121306120321043ba box19941_30_gram362_run32_eq (run_from_eq row19941Orientation.signs 32 3 0x31909130931093b891b4906292319031b980b94093b891b46094906292319031b980b9402130321093b891b4906292b1b980b9402153906292b1b9803210b26560b491749062 box19941_30_gram362_run64_eq (box19941_30_gram362_run96_eq)))

def box19941_30_gram362 : Tree 12 := .close 99 0x31909130931093b891b4906292319031b980b94093b891b46094906292319031b980b9402130321093b891b4906292b1b980b9402153906292b1b9803210b26560b491749062653263b192b19081b6719761b98061b49174906264b192b19761b2519041612061b460b4917480732153605264b150b140b19781b671534121306120321043bab6a7b26561b460b49184b974a67487b381b38173b07364b1b671b34184b0612074ba71baa1b461b460b470b3605264b154b143b150b140b1b671b051b7316120
private theorem box19941_30_gram362_checked : box19941_30_gram362.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram361_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram362_run (by decide +kernel)

private def box19941_30_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram361_right.bind (run row19941Orientation.signs 32 0x206550b460b3b6a365a3b063a653536260526532a5b1a3b153b150b1b341b0315031403163b06320321043bab6a721b5a1b4a653b25360526532a5b1a3b163b153b143b150b1b671b251b341b731b0316120))).map Grid.toRows)
private def box19941_30_gram363_run0 : Option (Grid 12) := box19941_30_gram363_run0Rows.map Grid.ofRows
private theorem box19941_30_gram363_run0_eq : (box19941_30_gram361_right.bind (run row19941Orientation.signs 32 0x206550b460b3b6a365a3b063a653536260526532a5b1a3b153b150b1b341b0315031403163b06320321043bab6a721b5a1b4a653b25360526532a5b1a3b163b153b143b150b1b671b251b341b731b0316120)) = box19941_30_gram363_run0 := by decide +kernel

private def box19941_30_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram363_run0.bind (run row19941Orientation.signs 9 0x206550b460b3b6a365a3b063a65353626052))).map Grid.toRows)
private def box19941_30_gram363_run32 : Option (Grid 12) := box19941_30_gram363_run32Rows.map Grid.ofRows
private theorem box19941_30_gram363_run32_eq : (box19941_30_gram363_run0.bind (run row19941Orientation.signs 9 0x206550b460b3b6a365a3b063a65353626052)) = box19941_30_gram363_run32 := by decide +kernel

private theorem box19941_30_gram363_run : box19941_30_gram361_right.bind (run row19941Orientation.signs 41 0x206550b460b3b6a365a3b063a653536260526532a5b1a3b153b150b1b341b0315031403163b06320321043bab6a721b5a1b4a653b25360526532a5b1a3b163b153b143b150b1b671b251b341b731b0316120) = box19941_30_gram363_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x206550b460b3b6a365a3b063a653536260526532a5b1a3b153b150b1b341b0315031403163b06320321043bab6a721b5a1b4a653b25360526532a5b1a3b163b153b143b150b1b671b251b341b731b0316120 box19941_30_gram363_run0_eq (box19941_30_gram363_run32_eq)

def box19941_30_gram363 : Tree 12 := .close 41 0x206550b460b3b6a365a3b063a653536260526532a5b1a3b153b150b1b341b0315031403163b06320321043bab6a721b5a1b4a653b25360526532a5b1a3b163b153b143b150b1b671b251b341b731b0316120
private theorem box19941_30_gram363_checked : box19941_30_gram363.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram361_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram363_run (by decide +kernel)

def box19941_30_gram361 : Tree 12 := .split 41 0xb6a760b4a67464b1b6a761b4a67464b1b671b6a7a67464b1b6a7a67464b1612080736052653263b8b6a7b6716120617587b3b073605250b1a671b3417031403175ba74ba43ba71baa5b4a1b4b07354b143b1 1 11 (91626854615041) box19941_30_gram362 box19941_30_gram363
private theorem box19941_30_gram361_checked : box19941_30_gram361.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram355_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram361_run box19941_30_gram361_left_eq box19941_30_gram361_right_eq box19941_30_gram362_checked box19941_30_gram363_checked

def box19941_30_gram355 : Tree 12 := .split 8 0x63b865716153708187b381b3b671b731 4 11 (63558453405296) box19941_30_gram356 box19941_30_gram361
theorem box19941_30_gram355_checked : box19941_30_gram355.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram354_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram355_run box19941_30_gram355_left_eq box19941_30_gram355_right_eq box19941_30_gram356_checked box19941_30_gram361_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
