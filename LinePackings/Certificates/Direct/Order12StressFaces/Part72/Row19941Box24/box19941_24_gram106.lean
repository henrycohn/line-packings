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
private def box19941_24_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram80_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_24_gram106_run0 : Option (Grid 12) := box19941_24_gram106_run0Rows.map Grid.ofRows
private theorem box19941_24_gram106_run0_eq : (box19941_24_gram80_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_24_gram106_run0 := by decide +kernel

private theorem box19941_24_gram106_run : box19941_24_gram80_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_24_gram106_run0 :=
  box19941_24_gram106_run0_eq

private def box19941_24_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram106_run0 0 0 1 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram106_left : Option (Grid 12) := box19941_24_gram106_leftRows.map Grid.ofRows
private theorem box19941_24_gram106_left_eq : splitChild? row19941Orientation.signs box19941_24_gram106_run0 0 0 1 11 (60678974701466) false = box19941_24_gram106_left := by decide +kernel

private def box19941_24_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram106_run0 0 0 1 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram106_right : Option (Grid 12) := box19941_24_gram106_rightRows.map Grid.ofRows
private theorem box19941_24_gram106_right_eq : splitChild? row19941Orientation.signs box19941_24_gram106_run0 0 0 1 11 (60678974701466) true = box19941_24_gram106_right := by decide +kernel

private def box19941_24_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram106_left.bind (run row19941Orientation.signs 32 0xb06460526532635164b061b0b6808694b65260526532635164b061b0b21032102153b65260526532b671635184b061b05310b21080b3b652605250b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_24_gram107_run0 : Option (Grid 12) := box19941_24_gram107_run0Rows.map Grid.ofRows
private theorem box19941_24_gram107_run0_eq : (box19941_24_gram106_left.bind (run row19941Orientation.signs 32 0xb06460526532635164b061b0b6808694b65260526532635164b061b0b21032102153b65260526532b671635184b061b05310b21080b3b652605250b140b1b671b251b051b731b031)) = box19941_24_gram107_run0 := by decide +kernel

private def box19941_24_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram107_run0.bind (run row19941Orientation.signs 4 0xb064605265326351))).map Grid.toRows)
private def box19941_24_gram107_run32 : Option (Grid 12) := box19941_24_gram107_run32Rows.map Grid.ofRows
private theorem box19941_24_gram107_run32_eq : (box19941_24_gram107_run0.bind (run row19941Orientation.signs 4 0xb064605265326351)) = box19941_24_gram107_run32 := by decide +kernel

private theorem box19941_24_gram107_run : box19941_24_gram106_left.bind (run row19941Orientation.signs 36 0xb06460526532635164b061b0b6808694b65260526532635164b061b0b21032102153b65260526532b671635184b061b05310b21080b3b652605250b140b1b671b251b051b731b031) = box19941_24_gram107_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xb06460526532635164b061b0b6808694b65260526532635164b061b0b21032102153b65260526532b671635184b061b05310b21080b3b652605250b140b1b671b251b051b731b031 box19941_24_gram107_run0_eq (box19941_24_gram107_run32_eq)

def box19941_24_gram107 : Tree 12 := .close 36 0xb06460526532635164b061b0b6808694b65260526532635164b061b0b21032102153b65260526532b671635184b061b05310b21080b3b652605250b140b1b671b251b051b731b031
private theorem box19941_24_gram107_checked : box19941_24_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram106_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram107_run (by decide +kernel)

private def box19941_24_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram106_right.bind (run row19941Orientation.signs 21 0x6532632061206052653250b1b671657163206120b073605270b150b1b073708181b3b652b251b051b731))).map Grid.toRows)
private def box19941_24_gram108_run0 : Option (Grid 12) := box19941_24_gram108_run0Rows.map Grid.ofRows
private theorem box19941_24_gram108_run0_eq : (box19941_24_gram106_right.bind (run row19941Orientation.signs 21 0x6532632061206052653250b1b671657163206120b073605270b150b1b073708181b3b652b251b051b731)) = box19941_24_gram108_run0 := by decide +kernel

private theorem box19941_24_gram108_run : box19941_24_gram106_right.bind (run row19941Orientation.signs 21 0x6532632061206052653250b1b671657163206120b073605270b150b1b073708181b3b652b251b051b731) = box19941_24_gram108_run0 :=
  box19941_24_gram108_run0_eq

private def box19941_24_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram108_run0 0 0 4 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram108_left : Option (Grid 12) := box19941_24_gram108_leftRows.map Grid.ofRows
private theorem box19941_24_gram108_left_eq : splitChild? row19941Orientation.signs box19941_24_gram108_run0 0 0 4 11 (37951765890127) false = box19941_24_gram108_left := by decide +kernel

private def box19941_24_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram108_run0 0 0 4 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram108_right : Option (Grid 12) := box19941_24_gram108_rightRows.map Grid.ofRows
private theorem box19941_24_gram108_right_eq : splitChild? row19941Orientation.signs box19941_24_gram108_run0 0 0 4 11 (37951765890127) true = box19941_24_gram108_right := by decide +kernel

private def box19941_24_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram108_left.bind (run row19941Orientation.signs 32 0x61b460b4b0732153605270b1b671503184b064b021306120321043ba60b4a8b3b7a321536052b671a34153415031403121306120321043baa3b421534351534143baa2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_24_gram109_run0 : Option (Grid 12) := box19941_24_gram109_run0Rows.map Grid.ofRows
private theorem box19941_24_gram109_run0_eq : (box19941_24_gram108_left.bind (run row19941Orientation.signs 32 0x61b460b4b0732153605270b1b671503184b064b021306120321043ba60b4a8b3b7a321536052b671a34153415031403121306120321043baa3b421534351534143baa2b5a5b4a1b454b1)) = box19941_24_gram109_run0 := by decide +kernel

private def box19941_24_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram109_run0.bind (run row19941Orientation.signs 5 0x61b460b4b07321536052))).map Grid.toRows)
private def box19941_24_gram109_run32 : Option (Grid 12) := box19941_24_gram109_run32Rows.map Grid.ofRows
private theorem box19941_24_gram109_run32_eq : (box19941_24_gram109_run0.bind (run row19941Orientation.signs 5 0x61b460b4b07321536052)) = box19941_24_gram109_run32 := by decide +kernel

private theorem box19941_24_gram109_run : box19941_24_gram108_left.bind (run row19941Orientation.signs 37 0x61b460b4b0732153605270b1b671503184b064b021306120321043ba60b4a8b3b7a321536052b671a34153415031403121306120321043baa3b421534351534143baa2b5a5b4a1b454b1) = box19941_24_gram109_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x61b460b4b0732153605270b1b671503184b064b021306120321043ba60b4a8b3b7a321536052b671a34153415031403121306120321043baa3b421534351534143baa2b5a5b4a1b454b1 box19941_24_gram109_run0_eq (box19941_24_gram109_run32_eq)

private def box19941_24_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram109_run32 0 0 1 11 (66360776904301) false).map Grid.toRows)
private def box19941_24_gram109_left : Option (Grid 12) := box19941_24_gram109_leftRows.map Grid.ofRows
private theorem box19941_24_gram109_left_eq : splitChild? row19941Orientation.signs box19941_24_gram109_run32 0 0 1 11 (66360776904301) false = box19941_24_gram109_left := by decide +kernel

private def box19941_24_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram109_run32 0 0 1 11 (66360776904301) true).map Grid.toRows)
private def box19941_24_gram109_right : Option (Grid 12) := box19941_24_gram109_rightRows.map Grid.ofRows
private theorem box19941_24_gram109_right_eq : splitChild? row19941Orientation.signs box19941_24_gram109_run32 0 0 1 11 (66360776904301) true = box19941_24_gram109_right := by decide +kernel

private def box19941_24_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram109_left.bind (run row19941Orientation.signs 32 0xb064b654b0545062b65260526532b25164b0b68063502150652063205310321060b4869484b380b32153b6526052653264b154b143b150b140b1b671b251b051b0312130632061203210))).map Grid.toRows)
private def box19941_24_gram110_run0 : Option (Grid 12) := box19941_24_gram110_run0Rows.map Grid.ofRows
private theorem box19941_24_gram110_run0_eq : (box19941_24_gram109_left.bind (run row19941Orientation.signs 32 0xb064b654b0545062b65260526532b25164b0b68063502150652063205310321060b4869484b380b32153b6526052653264b154b143b150b140b1b671b251b051b0312130632061203210)) = box19941_24_gram110_run0 := by decide +kernel

private def box19941_24_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram110_run0.bind (run row19941Orientation.signs 5 0xb064b654b0545062b652))).map Grid.toRows)
private def box19941_24_gram110_run32 : Option (Grid 12) := box19941_24_gram110_run32Rows.map Grid.ofRows
private theorem box19941_24_gram110_run32_eq : (box19941_24_gram110_run0.bind (run row19941Orientation.signs 5 0xb064b654b0545062b652)) = box19941_24_gram110_run32 := by decide +kernel

private theorem box19941_24_gram110_run : box19941_24_gram109_left.bind (run row19941Orientation.signs 37 0xb064b654b0545062b65260526532b25164b0b68063502150652063205310321060b4869484b380b32153b6526052653264b154b143b150b140b1b671b251b051b0312130632061203210) = box19941_24_gram110_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xb064b654b0545062b65260526532b25164b0b68063502150652063205310321060b4869484b380b32153b6526052653264b154b143b150b140b1b671b251b051b0312130632061203210 box19941_24_gram110_run0_eq (box19941_24_gram110_run32_eq)

def box19941_24_gram110 : Tree 12 := .close 37 0xb064b654b0545062b65260526532b25164b0b68063502150652063205310321060b4869484b380b32153b6526052653264b154b143b150b140b1b671b251b051b0312130632061203210
private theorem box19941_24_gram110_checked : box19941_24_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram109_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram110_run (by decide +kernel)

private def box19941_24_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram109_right.bind (run row19941Orientation.signs 32 0x4098809480a390626052a0b150b140b1b051b03184b06520928660b48694b05482a3b0a380a3a253506260526532403184b064b0b6806320321043bab6a760b48694b654a8b3a0b3b7a380a3b0732153a04360526532b671a671a051a341534190415031403184b064b0b680213063206120321043bab6a760b486949184a8b3a1b3b7a380a32153a043605250b1b671a6714351a051a3415341403184b064b0213061203210a5b4a1b460b4b073b652605254b143b170b150b1b671b251b051213061203210))).map Grid.toRows)
private def box19941_24_gram111_run0 : Option (Grid 12) := box19941_24_gram111_run0Rows.map Grid.ofRows
private theorem box19941_24_gram111_run0_eq : (box19941_24_gram109_right.bind (run row19941Orientation.signs 32 0x4098809480a390626052a0b150b140b1b051b03184b06520928660b48694b05482a3b0a380a3a253506260526532403184b064b0b6806320321043bab6a760b48694b654a8b3a0b3b7a380a3b0732153a04360526532b671a671a051a341534190415031403184b064b0b680213063206120321043bab6a760b486949184a8b3a1b3b7a380a32153a043605250b1b671a6714351a051a3415341403184b064b0213061203210a5b4a1b460b4b073b652605254b143b170b150b1b671b251b051213061203210)) = box19941_24_gram111_run0 := by decide +kernel

private def box19941_24_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram111_run0.bind (run row19941Orientation.signs 32 0x4098809480a390626052a0b150b140b1b051b03184b06520928660b48694b05482a3b0a380a3a253506260526532403184b064b0b6806320321043bab6a760b48694b654a8b3a0b3b7a380a3b0732153a04360526532b671a671a051a341534190415031403184b064b0b680213063206120321043bab6a760b486949184a8b3a1b3b7a380a3))).map Grid.toRows)
private def box19941_24_gram111_run32 : Option (Grid 12) := box19941_24_gram111_run32Rows.map Grid.ofRows
private theorem box19941_24_gram111_run32_eq : (box19941_24_gram111_run0.bind (run row19941Orientation.signs 32 0x4098809480a390626052a0b150b140b1b051b03184b06520928660b48694b05482a3b0a380a3a253506260526532403184b064b0b6806320321043bab6a760b48694b654a8b3a0b3b7a380a3b0732153a04360526532b671a671a051a341534190415031403184b064b0b680213063206120321043bab6a760b486949184a8b3a1b3b7a380a3)) = box19941_24_gram111_run32 := by decide +kernel

private def box19941_24_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram111_run32.bind (run row19941Orientation.signs 32 0x4098809480a390626052a0b150b140b1b051b03184b06520928660b48694b05482a3b0a380a3a253506260526532403184b064b0b6806320321043bab6a760b48694b654a8b3))).map Grid.toRows)
private def box19941_24_gram111_run64 : Option (Grid 12) := box19941_24_gram111_run64Rows.map Grid.ofRows
private theorem box19941_24_gram111_run64_eq : (box19941_24_gram111_run32.bind (run row19941Orientation.signs 32 0x4098809480a390626052a0b150b140b1b051b03184b06520928660b48694b05482a3b0a380a3a253506260526532403184b064b0b6806320321043bab6a760b48694b654a8b3)) = box19941_24_gram111_run64 := by decide +kernel

private def box19941_24_gram111_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram111_run64.bind (run row19941Orientation.signs 3 0x4098809480a3))).map Grid.toRows)
private def box19941_24_gram111_run96 : Option (Grid 12) := box19941_24_gram111_run96Rows.map Grid.ofRows
private theorem box19941_24_gram111_run96_eq : (box19941_24_gram111_run64.bind (run row19941Orientation.signs 3 0x4098809480a3)) = box19941_24_gram111_run96 := by decide +kernel

private theorem box19941_24_gram111_run : box19941_24_gram109_right.bind (run row19941Orientation.signs 99 0x4098809480a390626052a0b150b140b1b051b03184b06520928660b48694b05482a3b0a380a3a253506260526532403184b064b0b6806320321043bab6a760b48694b654a8b3a0b3b7a380a3b0732153a04360526532b671a671a051a341534190415031403184b064b0b680213063206120321043bab6a760b486949184a8b3a1b3b7a380a32153a043605250b1b671a6714351a051a3415341403184b064b0213061203210a5b4a1b460b4b073b652605254b143b170b150b1b671b251b051213061203210) = box19941_24_gram111_run96 :=
  run_from_eq row19941Orientation.signs 32 67 0x4098809480a390626052a0b150b140b1b051b03184b06520928660b48694b05482a3b0a380a3a253506260526532403184b064b0b6806320321043bab6a760b48694b654a8b3a0b3b7a380a3b0732153a04360526532b671a671a051a341534190415031403184b064b0b680213063206120321043bab6a760b486949184a8b3a1b3b7a380a32153a043605250b1b671a6714351a051a3415341403184b064b0213061203210a5b4a1b460b4b073b652605254b143b170b150b1b671b251b051213061203210 box19941_24_gram111_run0_eq (run_from_eq row19941Orientation.signs 32 35 0x4098809480a390626052a0b150b140b1b051b03184b06520928660b48694b05482a3b0a380a3a253506260526532403184b064b0b6806320321043bab6a760b48694b654a8b3a0b3b7a380a3b0732153a04360526532b671a671a051a341534190415031403184b064b0b680213063206120321043bab6a760b486949184a8b3a1b3b7a380a3 box19941_24_gram111_run32_eq (run_from_eq row19941Orientation.signs 32 3 0x4098809480a390626052a0b150b140b1b051b03184b06520928660b48694b05482a3b0a380a3a253506260526532403184b064b0b6806320321043bab6a760b48694b654a8b3 box19941_24_gram111_run64_eq (box19941_24_gram111_run96_eq)))

def box19941_24_gram111 : Tree 12 := .close 99 0x4098809480a390626052a0b150b140b1b051b03184b06520928660b48694b05482a3b0a380a3a253506260526532403184b064b0b6806320321043bab6a760b48694b654a8b3a0b3b7a380a3b0732153a04360526532b671a671a051a341534190415031403184b064b0b680213063206120321043bab6a760b486949184a8b3a1b3b7a380a32153a043605250b1b671a6714351a051a3415341403184b064b0213061203210a5b4a1b460b4b073b652605254b143b170b150b1b671b251b051213061203210
private theorem box19941_24_gram111_checked : box19941_24_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram109_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram111_run (by decide +kernel)

def box19941_24_gram109 : Tree 12 := .split 37 0x61b460b4b0732153605270b1b671503184b064b021306120321043ba60b4a8b3b7a321536052b671a34153415031403121306120321043baa3b421534351534143baa2b5a5b4a1b454b1 1 11 (66360776904301) box19941_24_gram110 box19941_24_gram111
private theorem box19941_24_gram109_checked : box19941_24_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram108_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram109_run box19941_24_gram109_left_eq box19941_24_gram109_right_eq box19941_24_gram110_checked box19941_24_gram111_checked

private def box19941_24_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram108_right.bind (run row19941Orientation.signs 9 0x435184b043baa1b461b4a0b464b154b140b1))).map Grid.toRows)
private def box19941_24_gram112_run0 : Option (Grid 12) := box19941_24_gram112_run0Rows.map Grid.ofRows
private theorem box19941_24_gram112_run0_eq : (box19941_24_gram108_right.bind (run row19941Orientation.signs 9 0x435184b043baa1b461b4a0b464b154b140b1)) = box19941_24_gram112_run0 := by decide +kernel

private theorem box19941_24_gram112_run : box19941_24_gram108_right.bind (run row19941Orientation.signs 9 0x435184b043baa1b461b4a0b464b154b140b1) = box19941_24_gram112_run0 :=
  box19941_24_gram112_run0_eq

private def box19941_24_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram112_run0 0 0 1 11 (66360776904301) false).map Grid.toRows)
private def box19941_24_gram112_left : Option (Grid 12) := box19941_24_gram112_leftRows.map Grid.ofRows
private theorem box19941_24_gram112_left_eq : splitChild? row19941Orientation.signs box19941_24_gram112_run0 0 0 1 11 (66360776904301) false = box19941_24_gram112_left := by decide +kernel

private def box19941_24_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram112_run0 0 0 1 11 (66360776904301) true).map Grid.toRows)
private def box19941_24_gram112_right : Option (Grid 12) := box19941_24_gram112_rightRows.map Grid.ofRows
private theorem box19941_24_gram112_right_eq : splitChild? row19941Orientation.signs box19941_24_gram112_run0 0 0 1 11 (66360776904301) true = box19941_24_gram112_right := by decide +kernel

private def box19941_24_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram112_left.bind (run row19941Orientation.signs 32 0x60b4b65460526532b671635164b061b0b6a0b680b730a6306320a0b460b4869484b380b3b652605264b154b1a3b143b1a0b170b150b140b1b671b251b051b031))).map Grid.toRows)
private def box19941_24_gram113_run0 : Option (Grid 12) := box19941_24_gram113_run0Rows.map Grid.ofRows
private theorem box19941_24_gram113_run0_eq : (box19941_24_gram112_left.bind (run row19941Orientation.signs 32 0x60b4b65460526532b671635164b061b0b6a0b680b730a6306320a0b460b4869484b380b3b652605264b154b1a3b143b1a0b170b150b140b1b671b251b051b031)) = box19941_24_gram113_run0 := by decide +kernel

private theorem box19941_24_gram113_run : box19941_24_gram112_left.bind (run row19941Orientation.signs 32 0x60b4b65460526532b671635164b061b0b6a0b680b730a6306320a0b460b4869484b380b3b652605264b154b1a3b143b1a0b170b150b140b1b671b251b051b031) = box19941_24_gram113_run0 :=
  box19941_24_gram113_run0_eq

def box19941_24_gram113 : Tree 12 := .close 32 0x60b4b65460526532b671635164b061b0b6a0b680b730a6306320a0b460b4869484b380b3b652605264b154b1a3b143b1a0b170b150b140b1b671b251b051b031
private theorem box19941_24_gram113_checked : box19941_24_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram112_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram113_run (by decide +kernel)

private def box19941_24_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram112_right.bind (run row19941Orientation.signs 20 0x60b4b671612060b46052a0b150b140b1a051a341a5b4a1b4b073b65254b170b1b671b251b051b731))).map Grid.toRows)
private def box19941_24_gram114_run0 : Option (Grid 12) := box19941_24_gram114_run0Rows.map Grid.ofRows
private theorem box19941_24_gram114_run0_eq : (box19941_24_gram112_right.bind (run row19941Orientation.signs 20 0x60b4b671612060b46052a0b150b140b1a051a341a5b4a1b4b073b65254b170b1b671b251b051b731)) = box19941_24_gram114_run0 := by decide +kernel

private theorem box19941_24_gram114_run : box19941_24_gram112_right.bind (run row19941Orientation.signs 20 0x60b4b671612060b46052a0b150b140b1a051a341a5b4a1b4b073b65254b170b1b671b251b051b731) = box19941_24_gram114_run0 :=
  box19941_24_gram114_run0_eq

private def box19941_24_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram114_run0 0 0 3 11 (-123178798932651) false).map Grid.toRows)
private def box19941_24_gram114_left : Option (Grid 12) := box19941_24_gram114_leftRows.map Grid.ofRows
private theorem box19941_24_gram114_left_eq : splitChild? row19941Orientation.signs box19941_24_gram114_run0 0 0 3 11 (-123178798932651) false = box19941_24_gram114_left := by decide +kernel

private def box19941_24_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram114_run0 0 0 3 11 (-123178798932651) true).map Grid.toRows)
private def box19941_24_gram114_right : Option (Grid 12) := box19941_24_gram114_rightRows.map Grid.ofRows
private theorem box19941_24_gram114_right_eq : splitChild? row19941Orientation.signs box19941_24_gram114_run0 0 0 3 11 (-123178798932651) true = box19941_24_gram114_right := by decide +kernel

private def box19941_24_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram114_left.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b48694918480a37253a0b19781b05184b064b0b6808694918480a35062b051a051904184b064b0b6a7a0b460b480a3718381735062605250b140b1b671a6306120b6a7a0b460b49184a8b387b381b3b0736532a3b1b671b73164b0a63063206120))).map Grid.toRows)
private def box19941_24_gram115_run0 : Option (Grid 12) := box19941_24_gram115_run0Rows.map Grid.ofRows
private theorem box19941_24_gram115_run0_eq : (box19941_24_gram114_left.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b48694918480a37253a0b19781b05184b064b0b6808694918480a35062b051a051904184b064b0b6a7a0b460b480a3718381735062605250b140b1b671a6306120b6a7a0b460b49184a8b387b381b3b0736532a3b1b671b73164b0a63063206120)) = box19941_24_gram115_run0 := by decide +kernel

private def box19941_24_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram115_run0.bind (run row19941Orientation.signs 23 0x80949062927197617261618061b48694918480a37253a0b19781b05184b064b0b6808694918480a35062b051a051))).map Grid.toRows)
private def box19941_24_gram115_run32 : Option (Grid 12) := box19941_24_gram115_run32Rows.map Grid.ofRows
private theorem box19941_24_gram115_run32_eq : (box19941_24_gram115_run0.bind (run row19941Orientation.signs 23 0x80949062927197617261618061b48694918480a37253a0b19781b05184b064b0b6808694918480a35062b051a051)) = box19941_24_gram115_run32 := by decide +kernel

private theorem box19941_24_gram115_run : box19941_24_gram114_left.bind (run row19941Orientation.signs 55 0x80949062927197617261618061b48694918480a37253a0b19781b05184b064b0b6808694918480a35062b051a051904184b064b0b6a7a0b460b480a3718381735062605250b140b1b671a6306120b6a7a0b460b49184a8b387b381b3b0736532a3b1b671b73164b0a63063206120) = box19941_24_gram115_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x80949062927197617261618061b48694918480a37253a0b19781b05184b064b0b6808694918480a35062b051a051904184b064b0b6a7a0b460b480a3718381735062605250b140b1b671a6306120b6a7a0b460b49184a8b387b381b3b0736532a3b1b671b73164b0a63063206120 box19941_24_gram115_run0_eq (box19941_24_gram115_run32_eq)

def box19941_24_gram115 : Tree 12 := .close 55 0x80949062927197617261618061b48694918480a37253a0b19781b05184b064b0b6808694918480a35062b051a051904184b064b0b6a7a0b460b480a3718381735062605250b140b1b671a6306120b6a7a0b460b49184a8b387b381b3b0736532a3b1b671b73164b0a63063206120
private theorem box19941_24_gram115_checked : box19941_24_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram114_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram115_run (by decide +kernel)

private def box19941_24_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram114_right.bind (run row19941Orientation.signs 10 0x6540652060b46052653250b140b1b03164b06320))).map Grid.toRows)
private def box19941_24_gram116_run0 : Option (Grid 12) := box19941_24_gram116_run0Rows.map Grid.ofRows
private theorem box19941_24_gram116_run0_eq : (box19941_24_gram114_right.bind (run row19941Orientation.signs 10 0x6540652060b46052653250b140b1b03164b06320)) = box19941_24_gram116_run0 := by decide +kernel

private theorem box19941_24_gram116_run : box19941_24_gram114_right.bind (run row19941Orientation.signs 10 0x6540652060b46052653250b140b1b03164b06320) = box19941_24_gram116_run0 :=
  box19941_24_gram116_run0_eq

def box19941_24_gram116 : Tree 12 := .close 10 0x6540652060b46052653250b140b1b03164b06320
private theorem box19941_24_gram116_checked : box19941_24_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram114_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram116_run (by decide +kernel)

def box19941_24_gram114 : Tree 12 := .split 20 0x60b4b671612060b46052a0b150b140b1a051a341a5b4a1b4b073b65254b170b1b671b251b051b731 3 11 (-123178798932651) box19941_24_gram115 box19941_24_gram116
private theorem box19941_24_gram114_checked : box19941_24_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram112_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram114_run box19941_24_gram114_left_eq box19941_24_gram114_right_eq box19941_24_gram115_checked box19941_24_gram116_checked

def box19941_24_gram112 : Tree 12 := .split 9 0x435184b043baa1b461b4a0b464b154b140b1 1 11 (66360776904301) box19941_24_gram113 box19941_24_gram114
private theorem box19941_24_gram112_checked : box19941_24_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram108_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram112_run box19941_24_gram112_left_eq box19941_24_gram112_right_eq box19941_24_gram113_checked box19941_24_gram114_checked

def box19941_24_gram108 : Tree 12 := .split 21 0x6532632061206052653250b1b671657163206120b073605270b150b1b073708181b3b652b251b051b731 4 11 (37951765890127) box19941_24_gram109 box19941_24_gram112
private theorem box19941_24_gram108_checked : box19941_24_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram106_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram108_run box19941_24_gram108_left_eq box19941_24_gram108_right_eq box19941_24_gram109_checked box19941_24_gram112_checked

def box19941_24_gram106 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (60678974701466) box19941_24_gram107 box19941_24_gram108
theorem box19941_24_gram106_checked : box19941_24_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram80_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram106_run box19941_24_gram106_left_eq box19941_24_gram106_right_eq box19941_24_gram107_checked box19941_24_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
