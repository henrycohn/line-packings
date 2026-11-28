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
private theorem box19941_24_gram170_run : box19941_24_gram169_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram169_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram169_left

private def box19941_24_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram169_left 0 0 1 11 (94769787918475) false).map Grid.toRows)
private def box19941_24_gram170_left : Option (Grid 12) := box19941_24_gram170_leftRows.map Grid.ofRows
private theorem box19941_24_gram170_left_eq : splitChild? row19941Orientation.signs box19941_24_gram169_left 0 0 1 11 (94769787918475) false = box19941_24_gram170_left := by decide +kernel

private def box19941_24_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram169_left 0 0 1 11 (94769787918475) true).map Grid.toRows)
private def box19941_24_gram170_right : Option (Grid 12) := box19941_24_gram170_rightRows.map Grid.ofRows
private theorem box19941_24_gram170_right_eq : splitChild? row19941Orientation.signs box19941_24_gram169_left 0 0 1 11 (94769787918475) true = box19941_24_gram170_right := by decide +kernel

private def box19941_24_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram170_left.bind (run row19941Orientation.signs 2 0xb731b031))).map Grid.toRows)
private def box19941_24_gram171_run0 : Option (Grid 12) := box19941_24_gram171_run0Rows.map Grid.ofRows
private theorem box19941_24_gram171_run0_eq : (box19941_24_gram170_left.bind (run row19941Orientation.signs 2 0xb731b031)) = box19941_24_gram171_run0 := by decide +kernel

private theorem box19941_24_gram171_run : box19941_24_gram170_left.bind (run row19941Orientation.signs 2 0xb731b031) = box19941_24_gram171_run0 :=
  box19941_24_gram171_run0_eq

private def box19941_24_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram171_run0 0 0 4 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram171_left : Option (Grid 12) := box19941_24_gram171_leftRows.map Grid.ofRows
private theorem box19941_24_gram171_left_eq : splitChild? row19941Orientation.signs box19941_24_gram171_run0 0 0 4 11 (49315370295797) false = box19941_24_gram171_left := by decide +kernel

private def box19941_24_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram171_run0 0 0 4 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram171_right : Option (Grid 12) := box19941_24_gram171_rightRows.map Grid.ofRows
private theorem box19941_24_gram171_right_eq : splitChild? row19941Orientation.signs box19941_24_gram171_run0 0 0 4 11 (49315370295797) true = box19941_24_gram171_right := by decide +kernel

private theorem box19941_24_gram172_run : box19941_24_gram171_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram171_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram171_left

private def box19941_24_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram171_left 0 0 3 11 (-132186940527650) false).map Grid.toRows)
private def box19941_24_gram172_left : Option (Grid 12) := box19941_24_gram172_leftRows.map Grid.ofRows
private theorem box19941_24_gram172_left_eq : splitChild? row19941Orientation.signs box19941_24_gram171_left 0 0 3 11 (-132186940527650) false = box19941_24_gram172_left := by decide +kernel

private def box19941_24_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram171_left 0 0 3 11 (-132186940527650) true).map Grid.toRows)
private def box19941_24_gram172_right : Option (Grid 12) := box19941_24_gram172_rightRows.map Grid.ofRows
private theorem box19941_24_gram172_right_eq : splitChild? row19941Orientation.signs box19941_24_gram171_left 0 0 3 11 (-132186940527650) true = box19941_24_gram172_right := by decide +kernel

private def box19941_24_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram172_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram173_run0 : Option (Grid 12) := box19941_24_gram173_run0Rows.map Grid.ofRows
private theorem box19941_24_gram173_run0_eq : (box19941_24_gram172_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram173_run0 := by decide +kernel

private theorem box19941_24_gram173_run : box19941_24_gram172_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram173_run0 :=
  box19941_24_gram173_run0_eq

def box19941_24_gram173 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram173_checked : box19941_24_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram172_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram173_run (by decide +kernel)

private def box19941_24_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram172_right.bind (run row19941Orientation.signs 10 0x6532657163206120605250b1b073708187b381b3))).map Grid.toRows)
private def box19941_24_gram174_run0 : Option (Grid 12) := box19941_24_gram174_run0Rows.map Grid.ofRows
private theorem box19941_24_gram174_run0_eq : (box19941_24_gram172_right.bind (run row19941Orientation.signs 10 0x6532657163206120605250b1b073708187b381b3)) = box19941_24_gram174_run0 := by decide +kernel

private theorem box19941_24_gram174_run : box19941_24_gram172_right.bind (run row19941Orientation.signs 10 0x6532657163206120605250b1b073708187b381b3) = box19941_24_gram174_run0 :=
  box19941_24_gram174_run0_eq

private def box19941_24_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram174_run0 0 0 1 11 (83406183512805) false).map Grid.toRows)
private def box19941_24_gram174_left : Option (Grid 12) := box19941_24_gram174_leftRows.map Grid.ofRows
private theorem box19941_24_gram174_left_eq : splitChild? row19941Orientation.signs box19941_24_gram174_run0 0 0 1 11 (83406183512805) false = box19941_24_gram174_left := by decide +kernel

private def box19941_24_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram174_run0 0 0 1 11 (83406183512805) true).map Grid.toRows)
private def box19941_24_gram174_right : Option (Grid 12) := box19941_24_gram174_rightRows.map Grid.ofRows
private theorem box19941_24_gram174_right_eq : splitChild? row19941Orientation.signs box19941_24_gram174_run0 0 0 1 11 (83406183512805) true = box19941_24_gram174_right := by decide +kernel

private def box19941_24_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram174_left.bind (run row19941Orientation.signs 5 0x6320605250b1b051b731))).map Grid.toRows)
private def box19941_24_gram175_run0 : Option (Grid 12) := box19941_24_gram175_run0Rows.map Grid.ofRows
private theorem box19941_24_gram175_run0_eq : (box19941_24_gram174_left.bind (run row19941Orientation.signs 5 0x6320605250b1b051b731)) = box19941_24_gram175_run0 := by decide +kernel

private theorem box19941_24_gram175_run : box19941_24_gram174_left.bind (run row19941Orientation.signs 5 0x6320605250b1b051b731) = box19941_24_gram175_run0 :=
  box19941_24_gram175_run0_eq

private def box19941_24_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram175_run0 0 0 4 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram175_left : Option (Grid 12) := box19941_24_gram175_leftRows.map Grid.ofRows
private theorem box19941_24_gram175_left_eq : splitChild? row19941Orientation.signs box19941_24_gram175_run0 0 0 4 11 (37951765890127) false = box19941_24_gram175_left := by decide +kernel

private def box19941_24_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram175_run0 0 0 4 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram175_right : Option (Grid 12) := box19941_24_gram175_rightRows.map Grid.ofRows
private theorem box19941_24_gram175_right_eq : splitChild? row19941Orientation.signs box19941_24_gram175_run0 0 0 4 11 (37951765890127) true = box19941_24_gram175_right := by decide +kernel

private def box19941_24_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram175_left.bind (run row19941Orientation.signs 32 0x809480a3906260529231a03160b49384918490415031403184b064b081a3b0a380a3215343bab6a7a8b3a1b3a0b3b7a3a043b671a671a051a34153414031612043baa5b4a3b4a1b4918454b143b184b0))).map Grid.toRows)
private def box19941_24_gram176_run0 : Option (Grid 12) := box19941_24_gram176_run0Rows.map Grid.ofRows
private theorem box19941_24_gram176_run0_eq : (box19941_24_gram175_left.bind (run row19941Orientation.signs 32 0x809480a3906260529231a03160b49384918490415031403184b064b081a3b0a380a3215343bab6a7a8b3a1b3a0b3b7a3a043b671a671a051a34153414031612043baa5b4a3b4a1b4918454b143b184b0)) = box19941_24_gram176_run0 := by decide +kernel

private def box19941_24_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram176_run0.bind (run row19941Orientation.signs 8 0x809480a3906260529231a03160b49384))).map Grid.toRows)
private def box19941_24_gram176_run32 : Option (Grid 12) := box19941_24_gram176_run32Rows.map Grid.ofRows
private theorem box19941_24_gram176_run32_eq : (box19941_24_gram176_run0.bind (run row19941Orientation.signs 8 0x809480a3906260529231a03160b49384)) = box19941_24_gram176_run32 := by decide +kernel

private theorem box19941_24_gram176_run : box19941_24_gram175_left.bind (run row19941Orientation.signs 40 0x809480a3906260529231a03160b49384918490415031403184b064b081a3b0a380a3215343bab6a7a8b3a1b3a0b3b7a3a043b671a671a051a34153414031612043baa5b4a3b4a1b4918454b143b184b0) = box19941_24_gram176_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x809480a3906260529231a03160b49384918490415031403184b064b081a3b0a380a3215343bab6a7a8b3a1b3a0b3b7a3a043b671a671a051a34153414031612043baa5b4a3b4a1b4918454b143b184b0 box19941_24_gram176_run0_eq (box19941_24_gram176_run32_eq)

def box19941_24_gram176 : Tree 12 := .close 40 0x809480a3906260529231a03160b49384918490415031403184b064b081a3b0a380a3215343bab6a7a8b3a1b3a0b3b7a3a043b671a671a051a34153414031612043baa5b4a3b4a1b4918454b143b184b0
private theorem box19941_24_gram176_checked : box19941_24_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram175_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram176_run (by decide +kernel)

private def box19941_24_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram175_right.bind (run row19941Orientation.signs 20 0xb6a7a63060b484b064b0b6a780a3a0b4a8b3b671a3414031a6714351a051612043baa5b4a1b454b1))).map Grid.toRows)
private def box19941_24_gram177_run0 : Option (Grid 12) := box19941_24_gram177_run0Rows.map Grid.ofRows
private theorem box19941_24_gram177_run0_eq : (box19941_24_gram175_right.bind (run row19941Orientation.signs 20 0xb6a7a63060b484b064b0b6a780a3a0b4a8b3b671a3414031a6714351a051612043baa5b4a1b454b1)) = box19941_24_gram177_run0 := by decide +kernel

private theorem box19941_24_gram177_run : box19941_24_gram175_right.bind (run row19941Orientation.signs 20 0xb6a7a63060b484b064b0b6a780a3a0b4a8b3b671a3414031a6714351a051612043baa5b4a1b454b1) = box19941_24_gram177_run0 :=
  box19941_24_gram177_run0_eq

private def box19941_24_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram177_run0 0 0 3 11 (-124841968628733) false).map Grid.toRows)
private def box19941_24_gram177_left : Option (Grid 12) := box19941_24_gram177_leftRows.map Grid.ofRows
private theorem box19941_24_gram177_left_eq : splitChild? row19941Orientation.signs box19941_24_gram177_run0 0 0 3 11 (-124841968628733) false = box19941_24_gram177_left := by decide +kernel

private def box19941_24_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram177_run0 0 0 3 11 (-124841968628733) true).map Grid.toRows)
private def box19941_24_gram177_right : Option (Grid 12) := box19941_24_gram177_rightRows.map Grid.ofRows
private theorem box19941_24_gram177_right_eq : splitChild? row19941Orientation.signs box19941_24_gram177_run0 0 0 3 11 (-124841968628733) true = box19941_24_gram177_right := by decide +kernel

private def box19941_24_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram177_left.bind (run row19941Orientation.signs 32 0x809480a3906292b184b0b980b9409076b26560b49184a8b381738073605250b19781b671b251a3419041403184b064b043bab6a7918487b381b371b3a0b370b380a3b07343b1a0b1b731b031))).map Grid.toRows)
private def box19941_24_gram178_run0 : Option (Grid 12) := box19941_24_gram178_run0Rows.map Grid.ofRows
private theorem box19941_24_gram178_run0_eq : (box19941_24_gram177_left.bind (run row19941Orientation.signs 32 0x809480a3906292b184b0b980b9409076b26560b49184a8b381738073605250b19781b671b251a3419041403184b064b043bab6a7918487b381b371b3a0b370b380a3b07343b1a0b1b731b031)) = box19941_24_gram178_run0 := by decide +kernel

private def box19941_24_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram178_run0.bind (run row19941Orientation.signs 6 0x809480a3906292b184b0b980))).map Grid.toRows)
private def box19941_24_gram178_run32 : Option (Grid 12) := box19941_24_gram178_run32Rows.map Grid.ofRows
private theorem box19941_24_gram178_run32_eq : (box19941_24_gram178_run0.bind (run row19941Orientation.signs 6 0x809480a3906292b184b0b980)) = box19941_24_gram178_run32 := by decide +kernel

private theorem box19941_24_gram178_run : box19941_24_gram177_left.bind (run row19941Orientation.signs 38 0x809480a3906292b184b0b980b9409076b26560b49184a8b381738073605250b19781b671b251a3419041403184b064b043bab6a7918487b381b371b3a0b370b380a3b07343b1a0b1b731b031) = box19941_24_gram178_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x809480a3906292b184b0b980b9409076b26560b49184a8b381738073605250b19781b671b251a3419041403184b064b043bab6a7918487b381b371b3a0b370b380a3b07343b1a0b1b731b031 box19941_24_gram178_run0_eq (box19941_24_gram178_run32_eq)

def box19941_24_gram178 : Tree 12 := .close 38 0x809480a3906292b184b0b980b9409076b26560b49184a8b381738073605250b19781b671b251a3419041403184b064b043bab6a7918487b381b371b3a0b370b380a3b07343b1a0b1b731b031
private theorem box19941_24_gram178_checked : box19941_24_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram177_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram178_run (by decide +kernel)

private def box19941_24_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram177_right.bind (run row19941Orientation.signs 26 0xb6a7b671a63060b480a371838173632061203210b6a7a0b42153605250b1b67153414031a630612043ba60b4a8b387b381b3b073))).map Grid.toRows)
private def box19941_24_gram179_run0 : Option (Grid 12) := box19941_24_gram179_run0Rows.map Grid.ofRows
private theorem box19941_24_gram179_run0_eq : (box19941_24_gram177_right.bind (run row19941Orientation.signs 26 0xb6a7b671a63060b480a371838173632061203210b6a7a0b42153605250b1b67153414031a630612043ba60b4a8b387b381b3b073)) = box19941_24_gram179_run0 := by decide +kernel

private theorem box19941_24_gram179_run : box19941_24_gram177_right.bind (run row19941Orientation.signs 26 0xb6a7b671a63060b480a371838173632061203210b6a7a0b42153605250b1b67153414031a630612043ba60b4a8b387b381b3b073) = box19941_24_gram179_run0 :=
  box19941_24_gram179_run0_eq

private def box19941_24_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram179_run0 0 0 4 11 (43633568092962) false).map Grid.toRows)
private def box19941_24_gram179_left : Option (Grid 12) := box19941_24_gram179_leftRows.map Grid.ofRows
private theorem box19941_24_gram179_left_eq : splitChild? row19941Orientation.signs box19941_24_gram179_run0 0 0 4 11 (43633568092962) false = box19941_24_gram179_left := by decide +kernel

private def box19941_24_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram179_run0 0 0 4 11 (43633568092962) true).map Grid.toRows)
private def box19941_24_gram179_right : Option (Grid 12) := box19941_24_gram179_rightRows.map Grid.ofRows
private theorem box19941_24_gram179_right_eq : splitChild? row19941Orientation.signs box19941_24_gram179_run0 0 0 4 11 (43633568092962) true = box19941_24_gram179_right := by decide +kernel

private def box19941_24_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram179_left.bind (run row19941Orientation.signs 24 0x809480a390626052923150319384918484b0a8b3b0a380a3a051a34153419041403143baa5b4a1b460b4918454b143b1))).map Grid.toRows)
private def box19941_24_gram180_run0 : Option (Grid 12) := box19941_24_gram180_run0Rows.map Grid.ofRows
private theorem box19941_24_gram180_run0_eq : (box19941_24_gram179_left.bind (run row19941Orientation.signs 24 0x809480a390626052923150319384918484b0a8b3b0a380a3a051a34153419041403143baa5b4a1b460b4918454b143b1)) = box19941_24_gram180_run0 := by decide +kernel

private theorem box19941_24_gram180_run : box19941_24_gram179_left.bind (run row19941Orientation.signs 24 0x809480a390626052923150319384918484b0a8b3b0a380a3a051a34153419041403143baa5b4a1b460b4918454b143b1) = box19941_24_gram180_run0 :=
  box19941_24_gram180_run0_eq

def box19941_24_gram180 : Tree 12 := .close 24 0x809480a390626052923150319384918484b0a8b3b0a380a3a051a34153419041403143baa5b4a1b460b4918454b143b1
private theorem box19941_24_gram180_checked : box19941_24_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram179_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram180_run (by decide +kernel)

private def box19941_24_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram179_right.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b460b486949184978184b064b0b68086949184b05480a37253506284b064b0b68060b48694a8b380a3a341403184b064b0b68043bab6a78694a8b380a34351a051a34164b0b680a630a5b4a1b4a0b4869454b184b064b0))).map Grid.toRows)
private def box19941_24_gram181_run0 : Option (Grid 12) := box19941_24_gram181_run0Rows.map Grid.ofRows
private theorem box19941_24_gram181_run0_eq : (box19941_24_gram179_right.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b460b486949184978184b064b0b68086949184b05480a37253506284b064b0b68060b48694a8b380a3a341403184b064b0b68043bab6a78694a8b380a34351a051a34164b0b680a630a5b4a1b4a0b4869454b184b064b0)) = box19941_24_gram181_run0 := by decide +kernel

private def box19941_24_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram181_run0.bind (run row19941Orientation.signs 18 0x80949062927197617261618061b460b486949184978184b064b0b68086949184b05480a3))).map Grid.toRows)
private def box19941_24_gram181_run32 : Option (Grid 12) := box19941_24_gram181_run32Rows.map Grid.ofRows
private theorem box19941_24_gram181_run32_eq : (box19941_24_gram181_run0.bind (run row19941Orientation.signs 18 0x80949062927197617261618061b460b486949184978184b064b0b68086949184b05480a3)) = box19941_24_gram181_run32 := by decide +kernel

private theorem box19941_24_gram181_run : box19941_24_gram179_right.bind (run row19941Orientation.signs 50 0x80949062927197617261618061b460b486949184978184b064b0b68086949184b05480a37253506284b064b0b68060b48694a8b380a3a341403184b064b0b68043bab6a78694a8b380a34351a051a34164b0b680a630a5b4a1b4a0b4869454b184b064b0) = box19941_24_gram181_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x80949062927197617261618061b460b486949184978184b064b0b68086949184b05480a37253506284b064b0b68060b48694a8b380a3a341403184b064b0b68043bab6a78694a8b380a34351a051a34164b0b680a630a5b4a1b4a0b4869454b184b064b0 box19941_24_gram181_run0_eq (box19941_24_gram181_run32_eq)

def box19941_24_gram181 : Tree 12 := .close 50 0x80949062927197617261618061b460b486949184978184b064b0b68086949184b05480a37253506284b064b0b68060b48694a8b380a3a341403184b064b0b68043bab6a78694a8b380a34351a051a34164b0b680a630a5b4a1b4a0b4869454b184b064b0
private theorem box19941_24_gram181_checked : box19941_24_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram179_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram181_run (by decide +kernel)

def box19941_24_gram179 : Tree 12 := .split 26 0xb6a7b671a63060b480a371838173632061203210b6a7a0b42153605250b1b67153414031a630612043ba60b4a8b387b381b3b073 4 11 (43633568092962) box19941_24_gram180 box19941_24_gram181
private theorem box19941_24_gram179_checked : box19941_24_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram177_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram179_run box19941_24_gram179_left_eq box19941_24_gram179_right_eq box19941_24_gram180_checked box19941_24_gram181_checked

def box19941_24_gram177 : Tree 12 := .split 20 0xb6a7a63060b484b064b0b6a780a3a0b4a8b3b671a3414031a6714351a051612043baa5b4a1b454b1 3 11 (-124841968628733) box19941_24_gram178 box19941_24_gram179
private theorem box19941_24_gram177_checked : box19941_24_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram175_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram177_run box19941_24_gram177_left_eq box19941_24_gram177_right_eq box19941_24_gram178_checked box19941_24_gram179_checked

def box19941_24_gram175 : Tree 12 := .split 5 0x6320605250b1b051b731 4 11 (37951765890127) box19941_24_gram176 box19941_24_gram177
private theorem box19941_24_gram175_checked : box19941_24_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram174_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram175_run box19941_24_gram175_left_eq box19941_24_gram175_right_eq box19941_24_gram176_checked box19941_24_gram177_checked

private def box19941_24_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram174_right.bind (run row19941Orientation.signs 32 0x8094807390626052603292b150b1b981b251403184b02130321043ba63a791a4b974a97487a374a3817380732153a3414031a1b487b3a1b381b370b353b143b1b731b031))).map Grid.toRows)
private def box19941_24_gram182_run0 : Option (Grid 12) := box19941_24_gram182_run0Rows.map Grid.ofRows
private theorem box19941_24_gram182_run0_eq : (box19941_24_gram174_right.bind (run row19941Orientation.signs 32 0x8094807390626052603292b150b1b981b251403184b02130321043ba63a791a4b974a97487a374a3817380732153a3414031a1b487b3a1b381b370b353b143b1b731b031)) = box19941_24_gram182_run0 := by decide +kernel

private def box19941_24_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram182_run0.bind (run row19941Orientation.signs 2 0x80948073))).map Grid.toRows)
private def box19941_24_gram182_run32 : Option (Grid 12) := box19941_24_gram182_run32Rows.map Grid.ofRows
private theorem box19941_24_gram182_run32_eq : (box19941_24_gram182_run0.bind (run row19941Orientation.signs 2 0x80948073)) = box19941_24_gram182_run32 := by decide +kernel

private theorem box19941_24_gram182_run : box19941_24_gram174_right.bind (run row19941Orientation.signs 34 0x8094807390626052603292b150b1b981b251403184b02130321043ba63a791a4b974a97487a374a3817380732153a3414031a1b487b3a1b381b370b353b143b1b731b031) = box19941_24_gram182_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x8094807390626052603292b150b1b981b251403184b02130321043ba63a791a4b974a97487a374a3817380732153a3414031a1b487b3a1b381b370b353b143b1b731b031 box19941_24_gram182_run0_eq (box19941_24_gram182_run32_eq)

def box19941_24_gram182 : Tree 12 := .close 34 0x8094807390626052603292b150b1b981b251403184b02130321043ba63a791a4b974a97487a374a3817380732153a3414031a1b487b3a1b381b370b353b143b1b731b031
private theorem box19941_24_gram182_checked : box19941_24_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram174_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram182_run (by decide +kernel)

def box19941_24_gram174 : Tree 12 := .split 10 0x6532657163206120605250b1b073708187b381b3 1 11 (83406183512805) box19941_24_gram175 box19941_24_gram182
private theorem box19941_24_gram174_checked : box19941_24_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram172_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram174_run box19941_24_gram174_left_eq box19941_24_gram174_right_eq box19941_24_gram175_checked box19941_24_gram182_checked

def box19941_24_gram172 : Tree 12 := .split 0 0x0 3 11 (-132186940527650) box19941_24_gram173 box19941_24_gram174
private theorem box19941_24_gram172_checked : box19941_24_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram171_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram172_run box19941_24_gram172_left_eq box19941_24_gram172_right_eq box19941_24_gram173_checked box19941_24_gram174_checked

private def box19941_24_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram171_right.bind (run row19941Orientation.signs 8 0xb0737081b341435187b381b354b1b341))).map Grid.toRows)
private def box19941_24_gram183_run0 : Option (Grid 12) := box19941_24_gram183_run0Rows.map Grid.ofRows
private theorem box19941_24_gram183_run0_eq : (box19941_24_gram171_right.bind (run row19941Orientation.signs 8 0xb0737081b341435187b381b354b1b341)) = box19941_24_gram183_run0 := by decide +kernel

private theorem box19941_24_gram183_run : box19941_24_gram171_right.bind (run row19941Orientation.signs 8 0xb0737081b341435187b381b354b1b341) = box19941_24_gram183_run0 :=
  box19941_24_gram183_run0_eq

private def box19941_24_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram183_run0 0 0 1 11 (83406183512805) false).map Grid.toRows)
private def box19941_24_gram183_left : Option (Grid 12) := box19941_24_gram183_leftRows.map Grid.ofRows
private theorem box19941_24_gram183_left_eq : splitChild? row19941Orientation.signs box19941_24_gram183_run0 0 0 1 11 (83406183512805) false = box19941_24_gram183_left := by decide +kernel

private def box19941_24_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram183_run0 0 0 1 11 (83406183512805) true).map Grid.toRows)
private def box19941_24_gram183_right : Option (Grid 12) := box19941_24_gram183_rightRows.map Grid.ofRows
private theorem box19941_24_gram183_right_eq : splitChild? row19941Orientation.signs box19941_24_gram183_run0 0 0 1 11 (83406183512805) true = box19941_24_gram183_right := by decide +kernel

private def box19941_24_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram183_left.bind (run row19941Orientation.signs 19 0x6052653250b16320b073605250b170b4b0736571612074ba71baa1b4605250b140b1b051b731))).map Grid.toRows)
private def box19941_24_gram184_run0 : Option (Grid 12) := box19941_24_gram184_run0Rows.map Grid.ofRows
private theorem box19941_24_gram184_run0_eq : (box19941_24_gram183_left.bind (run row19941Orientation.signs 19 0x6052653250b16320b073605250b170b4b0736571612074ba71baa1b4605250b140b1b051b731)) = box19941_24_gram184_run0 := by decide +kernel

private theorem box19941_24_gram184_run : box19941_24_gram183_left.bind (run row19941Orientation.signs 19 0x6052653250b16320b073605250b170b4b0736571612074ba71baa1b4605250b140b1b051b731) = box19941_24_gram184_run0 :=
  box19941_24_gram184_run0_eq

private def box19941_24_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram184_run0 0 0 4 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram184_left : Option (Grid 12) := box19941_24_gram184_leftRows.map Grid.ofRows
private theorem box19941_24_gram184_left_eq : splitChild? row19941Orientation.signs box19941_24_gram184_run0 0 0 4 11 (60678974701466) false = box19941_24_gram184_left := by decide +kernel

private def box19941_24_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram184_run0 0 0 4 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram184_right : Option (Grid 12) := box19941_24_gram184_rightRows.map Grid.ofRows
private theorem box19941_24_gram184_right_eq : splitChild? row19941Orientation.signs box19941_24_gram184_run0 0 0 4 11 (60678974701466) true = box19941_24_gram184_right := by decide +kernel

private def box19941_24_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram184_left.bind (run row19941Orientation.signs 32 0x84b0b6a761b48173a6536052653264b150b140b1b671b341a3416320612043bab6a7b073605250b1a6714351b3417031612043ba71baa5b4a1b4b07354b1b341))).map Grid.toRows)
private def box19941_24_gram185_run0 : Option (Grid 12) := box19941_24_gram185_run0Rows.map Grid.ofRows
private theorem box19941_24_gram185_run0_eq : (box19941_24_gram184_left.bind (run row19941Orientation.signs 32 0x84b0b6a761b48173a6536052653264b150b140b1b671b341a3416320612043bab6a7b073605250b1a6714351b3417031612043ba71baa5b4a1b4b07354b1b341)) = box19941_24_gram185_run0 := by decide +kernel

private theorem box19941_24_gram185_run : box19941_24_gram184_left.bind (run row19941Orientation.signs 32 0x84b0b6a761b48173a6536052653264b150b140b1b671b341a3416320612043bab6a7b073605250b1a6714351b3417031612043ba71baa5b4a1b4b07354b1b341) = box19941_24_gram185_run0 :=
  box19941_24_gram185_run0_eq

private def box19941_24_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram185_run0 0 0 3 11 (-125704050509981) false).map Grid.toRows)
private def box19941_24_gram185_left : Option (Grid 12) := box19941_24_gram185_leftRows.map Grid.ofRows
private theorem box19941_24_gram185_left_eq : splitChild? row19941Orientation.signs box19941_24_gram185_run0 0 0 3 11 (-125704050509981) false = box19941_24_gram185_left := by decide +kernel

private def box19941_24_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram185_run0 0 0 3 11 (-125704050509981) true).map Grid.toRows)
private def box19941_24_gram185_right : Option (Grid 12) := box19941_24_gram185_rightRows.map Grid.ofRows
private theorem box19941_24_gram185_right_eq : splitChild? row19941Orientation.signs box19941_24_gram185_run0 0 0 3 11 (-125704050509981) true = box19941_24_gram185_right := by decide +kernel

private def box19941_24_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram185_left.bind (run row19941Orientation.signs 32 0x809480739062605250b140b192719761726184b061802130321061b460b48694917487b381b370b371838173b073807372532153605250b140b19781b671b3417531903184b064b043b021306120321074ba71bab6a760b4918487b381b380b370b3b0732153a6b164b153b1b671b731b0316120))).map Grid.toRows)
private def box19941_24_gram186_run0 : Option (Grid 12) := box19941_24_gram186_run0Rows.map Grid.ofRows
private theorem box19941_24_gram186_run0_eq : (box19941_24_gram185_left.bind (run row19941Orientation.signs 32 0x809480739062605250b140b192719761726184b061802130321061b460b48694917487b381b370b371838173b073807372532153605250b140b19781b671b3417531903184b064b043b021306120321074ba71bab6a760b4918487b381b380b370b3b0732153a6b164b153b1b671b731b0316120)) = box19941_24_gram186_run0 := by decide +kernel

private def box19941_24_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram186_run0.bind (run row19941Orientation.signs 26 0x809480739062605250b140b192719761726184b061802130321061b460b48694917487b381b370b371838173b073807372532153))).map Grid.toRows)
private def box19941_24_gram186_run32 : Option (Grid 12) := box19941_24_gram186_run32Rows.map Grid.ofRows
private theorem box19941_24_gram186_run32_eq : (box19941_24_gram186_run0.bind (run row19941Orientation.signs 26 0x809480739062605250b140b192719761726184b061802130321061b460b48694917487b381b370b371838173b073807372532153)) = box19941_24_gram186_run32 := by decide +kernel

private theorem box19941_24_gram186_run : box19941_24_gram185_left.bind (run row19941Orientation.signs 58 0x809480739062605250b140b192719761726184b061802130321061b460b48694917487b381b370b371838173b073807372532153605250b140b19781b671b3417531903184b064b043b021306120321074ba71bab6a760b4918487b381b380b370b3b0732153a6b164b153b1b671b731b0316120) = box19941_24_gram186_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x809480739062605250b140b192719761726184b061802130321061b460b48694917487b381b370b371838173b073807372532153605250b140b19781b671b3417531903184b064b043b021306120321074ba71bab6a760b4918487b381b380b370b3b0732153a6b164b153b1b671b731b0316120 box19941_24_gram186_run0_eq (box19941_24_gram186_run32_eq)

def box19941_24_gram186 : Tree 12 := .close 58 0x809480739062605250b140b192719761726184b061802130321061b460b48694917487b381b370b371838173b073807372532153605250b140b19781b671b3417531903184b064b043b021306120321074ba71bab6a760b4918487b381b380b370b3b0732153a6b164b153b1b671b731b0316120
private theorem box19941_24_gram186_checked : box19941_24_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram185_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram186_run (by decide +kernel)

private def box19941_24_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram185_right.bind (run row19941Orientation.signs 16 0xa630612060b464b1b671a0516320612060b48073605250b140b187b381b3b073))).map Grid.toRows)
private def box19941_24_gram187_run0 : Option (Grid 12) := box19941_24_gram187_run0Rows.map Grid.ofRows
private theorem box19941_24_gram187_run0_eq : (box19941_24_gram185_right.bind (run row19941Orientation.signs 16 0xa630612060b464b1b671a0516320612060b48073605250b140b187b381b3b073)) = box19941_24_gram187_run0 := by decide +kernel

private theorem box19941_24_gram187_run : box19941_24_gram185_right.bind (run row19941Orientation.signs 16 0xa630612060b464b1b671a0516320612060b48073605250b140b187b381b3b073) = box19941_24_gram187_run0 :=
  box19941_24_gram187_run0_eq

private def box19941_24_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram187_run0 0 0 1 11 (77724381309970) false).map Grid.toRows)
private def box19941_24_gram187_left : Option (Grid 12) := box19941_24_gram187_leftRows.map Grid.ofRows
private theorem box19941_24_gram187_left_eq : splitChild? row19941Orientation.signs box19941_24_gram187_run0 0 0 1 11 (77724381309970) false = box19941_24_gram187_left := by decide +kernel

private def box19941_24_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram187_run0 0 0 1 11 (77724381309970) true).map Grid.toRows)
private def box19941_24_gram187_right : Option (Grid 12) := box19941_24_gram187_rightRows.map Grid.ofRows
private theorem box19941_24_gram187_right_eq : splitChild? row19941Orientation.signs box19941_24_gram187_run0 0 0 1 11 (77724381309970) true = box19941_24_gram187_right := by decide +kernel

private def box19941_24_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram187_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b07260b63061b460b4b0545062605264b16351b680618061b460b48694653264b19781b68061808694918484b064b0b680b6a761b4869481738073703184b064b0a630632071bab6a7a1b487b36052a3b150b140b1b051b731))).map Grid.toRows)
private def box19941_24_gram188_run0 : Option (Grid 12) := box19941_24_gram188_run0Rows.map Grid.ofRows
private theorem box19941_24_gram188_run0_eq : (box19941_24_gram187_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b07260b63061b460b4b0545062605264b16351b680618061b460b48694653264b19781b68061808694918484b064b0b680b6a761b4869481738073703184b064b0a630632071bab6a7a1b487b36052a3b150b140b1b051b731)) = box19941_24_gram188_run0 := by decide +kernel

private def box19941_24_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram188_run0.bind (run row19941Orientation.signs 18 0x8094906292719761726161b07260b63061b460b4b0545062605264b16351b680618061b4))).map Grid.toRows)
private def box19941_24_gram188_run32 : Option (Grid 12) := box19941_24_gram188_run32Rows.map Grid.ofRows
private theorem box19941_24_gram188_run32_eq : (box19941_24_gram188_run0.bind (run row19941Orientation.signs 18 0x8094906292719761726161b07260b63061b460b4b0545062605264b16351b680618061b4)) = box19941_24_gram188_run32 := by decide +kernel

private theorem box19941_24_gram188_run : box19941_24_gram187_left.bind (run row19941Orientation.signs 50 0x8094906292719761726161b07260b63061b460b4b0545062605264b16351b680618061b460b48694653264b19781b68061808694918484b064b0b680b6a761b4869481738073703184b064b0a630632071bab6a7a1b487b36052a3b150b140b1b051b731) = box19941_24_gram188_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x8094906292719761726161b07260b63061b460b4b0545062605264b16351b680618061b460b48694653264b19781b68061808694918484b064b0b680b6a761b4869481738073703184b064b0a630632071bab6a7a1b487b36052a3b150b140b1b051b731 box19941_24_gram188_run0_eq (box19941_24_gram188_run32_eq)

def box19941_24_gram188 : Tree 12 := .close 50 0x8094906292719761726161b07260b63061b460b4b0545062605264b16351b680618061b460b48694653264b19781b68061808694918484b064b0b680b6a761b4869481738073703184b064b0a630632071bab6a7a1b487b36052a3b150b140b1b051b731
private theorem box19941_24_gram188_checked : box19941_24_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram187_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram188_run (by decide +kernel)

private def box19941_24_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram187_right.bind (run row19941Orientation.signs 32 0x809490626052653263b1927197617261904184b06180b6a761b460b4869491848173807372536052653263b19781b671703184b064b0a630612071bab6a7a1b460b487b381b36052653264b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_24_gram189_run0 : Option (Grid 12) := box19941_24_gram189_run0Rows.map Grid.ofRows
private theorem box19941_24_gram189_run0_eq : (box19941_24_gram187_right.bind (run row19941Orientation.signs 32 0x809490626052653263b1927197617261904184b06180b6a761b460b4869491848173807372536052653263b19781b671703184b064b0a630612071bab6a7a1b460b487b381b36052653264b150b140b1b671b731b031)) = box19941_24_gram189_run0 := by decide +kernel

private def box19941_24_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram189_run0.bind (run row19941Orientation.signs 11 0x809490626052653263b1927197617261904184b06180))).map Grid.toRows)
private def box19941_24_gram189_run32 : Option (Grid 12) := box19941_24_gram189_run32Rows.map Grid.ofRows
private theorem box19941_24_gram189_run32_eq : (box19941_24_gram189_run0.bind (run row19941Orientation.signs 11 0x809490626052653263b1927197617261904184b06180)) = box19941_24_gram189_run32 := by decide +kernel

private theorem box19941_24_gram189_run : box19941_24_gram187_right.bind (run row19941Orientation.signs 43 0x809490626052653263b1927197617261904184b06180b6a761b460b4869491848173807372536052653263b19781b671703184b064b0a630612071bab6a7a1b460b487b381b36052653264b150b140b1b671b731b031) = box19941_24_gram189_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x809490626052653263b1927197617261904184b06180b6a761b460b4869491848173807372536052653263b19781b671703184b064b0a630612071bab6a7a1b460b487b381b36052653264b150b140b1b671b731b031 box19941_24_gram189_run0_eq (box19941_24_gram189_run32_eq)

def box19941_24_gram189 : Tree 12 := .close 43 0x809490626052653263b1927197617261904184b06180b6a761b460b4869491848173807372536052653263b19781b671703184b064b0a630612071bab6a7a1b460b487b381b36052653264b150b140b1b671b731b031
private theorem box19941_24_gram189_checked : box19941_24_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram187_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram189_run (by decide +kernel)

def box19941_24_gram187 : Tree 12 := .split 16 0xa630612060b464b1b671a0516320612060b48073605250b140b187b381b3b073 1 11 (77724381309970) box19941_24_gram188 box19941_24_gram189
private theorem box19941_24_gram187_checked : box19941_24_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram185_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram187_run box19941_24_gram187_left_eq box19941_24_gram187_right_eq box19941_24_gram188_checked box19941_24_gram189_checked

def box19941_24_gram185 : Tree 12 := .split 32 0x84b0b6a761b48173a6536052653264b150b140b1b671b341a3416320612043bab6a7b073605250b1a6714351b3417031612043ba71baa5b4a1b4b07354b1b341 3 11 (-125704050509981) box19941_24_gram186 box19941_24_gram187
private theorem box19941_24_gram185_checked : box19941_24_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram184_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram185_run box19941_24_gram185_left_eq box19941_24_gram185_right_eq box19941_24_gram186_checked box19941_24_gram187_checked

private def box19941_24_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram184_right.bind (run row19941Orientation.signs 32 0xb6a761b4a6536152653264b1b6716370b6a760b4a65361526532b671637060b461526532b6716370b6a760b464b161b4a6536152653264b1b671637072306120b6a7a671a051a341703184b071baa5b4a1b474b154b140b1))).map Grid.toRows)
private def box19941_24_gram190_run0 : Option (Grid 12) := box19941_24_gram190_run0Rows.map Grid.ofRows
private theorem box19941_24_gram190_run0_eq : (box19941_24_gram184_right.bind (run row19941Orientation.signs 32 0xb6a761b4a6536152653264b1b6716370b6a760b4a65361526532b671637060b461526532b6716370b6a760b464b161b4a6536152653264b1b671637072306120b6a7a671a051a341703184b071baa5b4a1b474b154b140b1)) = box19941_24_gram190_run0 := by decide +kernel

private def box19941_24_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram190_run0.bind (run row19941Orientation.signs 12 0xb6a761b4a6536152653264b1b6716370b6a760b4a6536152))).map Grid.toRows)
private def box19941_24_gram190_run32 : Option (Grid 12) := box19941_24_gram190_run32Rows.map Grid.ofRows
private theorem box19941_24_gram190_run32_eq : (box19941_24_gram190_run0.bind (run row19941Orientation.signs 12 0xb6a761b4a6536152653264b1b6716370b6a760b4a6536152)) = box19941_24_gram190_run32 := by decide +kernel

private theorem box19941_24_gram190_run : box19941_24_gram184_right.bind (run row19941Orientation.signs 44 0xb6a761b4a6536152653264b1b6716370b6a760b4a65361526532b671637060b461526532b6716370b6a760b464b161b4a6536152653264b1b671637072306120b6a7a671a051a341703184b071baa5b4a1b474b154b140b1) = box19941_24_gram190_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb6a761b4a6536152653264b1b6716370b6a760b4a65361526532b671637060b461526532b6716370b6a760b464b161b4a6536152653264b1b671637072306120b6a7a671a051a341703184b071baa5b4a1b474b154b140b1 box19941_24_gram190_run0_eq (box19941_24_gram190_run32_eq)

private def box19941_24_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram190_run32 0 0 3 11 (-128069684428926) false).map Grid.toRows)
private def box19941_24_gram190_left : Option (Grid 12) := box19941_24_gram190_leftRows.map Grid.ofRows
private theorem box19941_24_gram190_left_eq : splitChild? row19941Orientation.signs box19941_24_gram190_run32 0 0 3 11 (-128069684428926) false = box19941_24_gram190_left := by decide +kernel

private def box19941_24_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram190_run32 0 0 3 11 (-128069684428926) true).map Grid.toRows)
private def box19941_24_gram190_right : Option (Grid 12) := box19941_24_gram190_rightRows.map Grid.ofRows
private theorem box19941_24_gram190_right_eq : splitChild? row19941Orientation.signs box19941_24_gram190_run32 0 0 3 11 (-128069684428926) true = box19941_24_gram190_right := by decide +kernel

private def box19941_24_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram190_left.bind (run row19941Orientation.signs 32 0xb6a1b691b98091a690a6907661b4a0b490b490a4b974a9749174a964b0738073a063a653536261526052653264b150b19781b671b3419041403163b021306120321074baa3b7b6a7a08761b460b49184a8b387b381b3b0732153a6b164b153b143b1b671b731b031))).map Grid.toRows)
private def box19941_24_gram191_run0 : Option (Grid 12) := box19941_24_gram191_run0Rows.map Grid.ofRows
private theorem box19941_24_gram191_run0_eq : (box19941_24_gram190_left.bind (run row19941Orientation.signs 32 0xb6a1b691b98091a690a6907661b4a0b490b490a4b974a9749174a964b0738073a063a653536261526052653264b150b19781b671b3419041403163b021306120321074baa3b7b6a7a08761b460b49184a8b387b381b3b0732153a6b164b153b143b1b671b731b031)) = box19941_24_gram191_run0 := by decide +kernel

private def box19941_24_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram191_run0.bind (run row19941Orientation.signs 20 0xb6a1b691b98091a690a6907661b4a0b490b490a4b974a9749174a964b0738073a063a65353626152))).map Grid.toRows)
private def box19941_24_gram191_run32 : Option (Grid 12) := box19941_24_gram191_run32Rows.map Grid.ofRows
private theorem box19941_24_gram191_run32_eq : (box19941_24_gram191_run0.bind (run row19941Orientation.signs 20 0xb6a1b691b98091a690a6907661b4a0b490b490a4b974a9749174a964b0738073a063a65353626152)) = box19941_24_gram191_run32 := by decide +kernel

private theorem box19941_24_gram191_run : box19941_24_gram190_left.bind (run row19941Orientation.signs 52 0xb6a1b691b98091a690a6907661b4a0b490b490a4b974a9749174a964b0738073a063a653536261526052653264b150b19781b671b3419041403163b021306120321074baa3b7b6a7a08761b460b49184a8b387b381b3b0732153a6b164b153b143b1b671b731b031) = box19941_24_gram191_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0xb6a1b691b98091a690a6907661b4a0b490b490a4b974a9749174a964b0738073a063a653536261526052653264b150b19781b671b3419041403163b021306120321074baa3b7b6a7a08761b460b49184a8b387b381b3b0732153a6b164b153b143b1b671b731b031 box19941_24_gram191_run0_eq (box19941_24_gram191_run32_eq)

def box19941_24_gram191 : Tree 12 := .close 52 0xb6a1b691b98091a690a6907661b4a0b490b490a4b974a9749174a964b0738073a063a653536261526052653264b150b19781b671b3419041403163b021306120321074baa3b7b6a7a08761b460b49184a8b387b381b3b0732153a6b164b153b143b1b671b731b031
private theorem box19941_24_gram191_checked : box19941_24_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram190_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram191_run (by decide +kernel)

private def box19941_24_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram190_right.bind (run row19941Orientation.signs 32 0x908480b3b0639062605250b140b1b6a19261b05184b063b092b08490b980b940b26561b460b49084b654b05480b3b063906250626152653264b1b6a192a1b051904184b063b0613021303210a27621b5b265a6b461b460b49184a964b654b263a25350626532a6b164b1b6a17261b05184b063b061b460b4b654b05450626152653264b1b6a16370a27661b460b4b654a6546152653264b1b6a1637061b460b4b6546152653264b1b6716370b6a760b4a65361526532b671637060b48173807361526052653250b140b1b671637061b460b487b381b3b073))).map Grid.toRows)
private def box19941_24_gram192_run0 : Option (Grid 12) := box19941_24_gram192_run0Rows.map Grid.ofRows
private theorem box19941_24_gram192_run0_eq : (box19941_24_gram190_right.bind (run row19941Orientation.signs 32 0x908480b3b0639062605250b140b1b6a19261b05184b063b092b08490b980b940b26561b460b49084b654b05480b3b063906250626152653264b1b6a192a1b051904184b063b0613021303210a27621b5b265a6b461b460b49184a964b654b263a25350626532a6b164b1b6a17261b05184b063b061b460b4b654b05450626152653264b1b6a16370a27661b460b4b654a6546152653264b1b6a1637061b460b4b6546152653264b1b6716370b6a760b4a65361526532b671637060b48173807361526052653250b140b1b671637061b460b487b381b3b073)) = box19941_24_gram192_run0 := by decide +kernel

private def box19941_24_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram192_run0.bind (run row19941Orientation.signs 32 0x908480b3b0639062605250b140b1b6a19261b05184b063b092b08490b980b940b26561b460b49084b654b05480b3b063906250626152653264b1b6a192a1b051904184b063b0613021303210a27621b5b265a6b461b460b49184a964b654b263a25350626532a6b164b1b6a17261b05184b063b061b460b4b654b05450626152653264b1b6a16370a27661b460b4b654a6546152653264b1))).map Grid.toRows)
private def box19941_24_gram192_run32 : Option (Grid 12) := box19941_24_gram192_run32Rows.map Grid.ofRows
private theorem box19941_24_gram192_run32_eq : (box19941_24_gram192_run0.bind (run row19941Orientation.signs 32 0x908480b3b0639062605250b140b1b6a19261b05184b063b092b08490b980b940b26561b460b49084b654b05480b3b063906250626152653264b1b6a192a1b051904184b063b0613021303210a27621b5b265a6b461b460b49184a964b654b263a25350626532a6b164b1b6a17261b05184b063b061b460b4b654b05450626152653264b1b6a16370a27661b460b4b654a6546152653264b1)) = box19941_24_gram192_run32 := by decide +kernel

private def box19941_24_gram192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram192_run32.bind (run row19941Orientation.signs 32 0x908480b3b0639062605250b140b1b6a19261b05184b063b092b08490b980b940b26561b460b49084b654b05480b3b063906250626152653264b1b6a192a1b051904184b063b0613021303210a27621b5b265a6b461b460b4))).map Grid.toRows)
private def box19941_24_gram192_run64 : Option (Grid 12) := box19941_24_gram192_run64Rows.map Grid.ofRows
private theorem box19941_24_gram192_run64_eq : (box19941_24_gram192_run32.bind (run row19941Orientation.signs 32 0x908480b3b0639062605250b140b1b6a19261b05184b063b092b08490b980b940b26561b460b49084b654b05480b3b063906250626152653264b1b6a192a1b051904184b063b0613021303210a27621b5b265a6b461b460b4)) = box19941_24_gram192_run64 := by decide +kernel

private def box19941_24_gram192_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram192_run64.bind (run row19941Orientation.signs 12 0x908480b3b0639062605250b140b1b6a19261b05184b063b0))).map Grid.toRows)
private def box19941_24_gram192_run96 : Option (Grid 12) := box19941_24_gram192_run96Rows.map Grid.ofRows
private theorem box19941_24_gram192_run96_eq : (box19941_24_gram192_run64.bind (run row19941Orientation.signs 12 0x908480b3b0639062605250b140b1b6a19261b05184b063b0)) = box19941_24_gram192_run96 := by decide +kernel

private theorem box19941_24_gram192_run : box19941_24_gram190_right.bind (run row19941Orientation.signs 108 0x908480b3b0639062605250b140b1b6a19261b05184b063b092b08490b980b940b26561b460b49084b654b05480b3b063906250626152653264b1b6a192a1b051904184b063b0613021303210a27621b5b265a6b461b460b49184a964b654b263a25350626532a6b164b1b6a17261b05184b063b061b460b4b654b05450626152653264b1b6a16370a27661b460b4b654a6546152653264b1b6a1637061b460b4b6546152653264b1b6716370b6a760b4a65361526532b671637060b48173807361526052653250b140b1b671637061b460b487b381b3b073) = box19941_24_gram192_run96 :=
  run_from_eq row19941Orientation.signs 32 76 0x908480b3b0639062605250b140b1b6a19261b05184b063b092b08490b980b940b26561b460b49084b654b05480b3b063906250626152653264b1b6a192a1b051904184b063b0613021303210a27621b5b265a6b461b460b49184a964b654b263a25350626532a6b164b1b6a17261b05184b063b061b460b4b654b05450626152653264b1b6a16370a27661b460b4b654a6546152653264b1b6a1637061b460b4b6546152653264b1b6716370b6a760b4a65361526532b671637060b48173807361526052653250b140b1b671637061b460b487b381b3b073 box19941_24_gram192_run0_eq (run_from_eq row19941Orientation.signs 32 44 0x908480b3b0639062605250b140b1b6a19261b05184b063b092b08490b980b940b26561b460b49084b654b05480b3b063906250626152653264b1b6a192a1b051904184b063b0613021303210a27621b5b265a6b461b460b49184a964b654b263a25350626532a6b164b1b6a17261b05184b063b061b460b4b654b05450626152653264b1b6a16370a27661b460b4b654a6546152653264b1 box19941_24_gram192_run32_eq (run_from_eq row19941Orientation.signs 32 12 0x908480b3b0639062605250b140b1b6a19261b05184b063b092b08490b980b940b26561b460b49084b654b05480b3b063906250626152653264b1b6a192a1b051904184b063b0613021303210a27621b5b265a6b461b460b4 box19941_24_gram192_run64_eq (box19941_24_gram192_run96_eq)))

def box19941_24_gram192 : Tree 12 := .close 108 0x908480b3b0639062605250b140b1b6a19261b05184b063b092b08490b980b940b26561b460b49084b654b05480b3b063906250626152653264b1b6a192a1b051904184b063b0613021303210a27621b5b265a6b461b460b49184a964b654b263a25350626532a6b164b1b6a17261b05184b063b061b460b4b654b05450626152653264b1b6a16370a27661b460b4b654a6546152653264b1b6a1637061b460b4b6546152653264b1b6716370b6a760b4a65361526532b671637060b48173807361526052653250b140b1b671637061b460b487b381b3b073
private theorem box19941_24_gram192_checked : box19941_24_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram190_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram192_run (by decide +kernel)

def box19941_24_gram190 : Tree 12 := .split 44 0xb6a761b4a6536152653264b1b6716370b6a760b4a65361526532b671637060b461526532b6716370b6a760b464b161b4a6536152653264b1b671637072306120b6a7a671a051a341703184b071baa5b4a1b474b154b140b1 3 11 (-128069684428926) box19941_24_gram191 box19941_24_gram192
private theorem box19941_24_gram190_checked : box19941_24_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram184_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram190_run box19941_24_gram190_left_eq box19941_24_gram190_right_eq box19941_24_gram191_checked box19941_24_gram192_checked

def box19941_24_gram184 : Tree 12 := .split 19 0x6052653250b16320b073605250b170b4b0736571612074ba71baa1b4605250b140b1b051b731 4 11 (60678974701466) box19941_24_gram185 box19941_24_gram190
private theorem box19941_24_gram184_checked : box19941_24_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram183_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram184_run box19941_24_gram184_left_eq box19941_24_gram184_right_eq box19941_24_gram185_checked box19941_24_gram190_checked

private def box19941_24_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram183_right.bind (run row19941Orientation.signs 32 0x80949062605292b150b1b25184b0b98021303210b26560b49174b0738073b6a7908790769184b97487b370b38073a65321536052653264b153b150b19781b671b341403184b0213063206120321074baa3b7a5b487b381b371b370b3b07361532153b652605254b153b143b150b1b251b341b731b031))).map Grid.toRows)
private def box19941_24_gram193_run0 : Option (Grid 12) := box19941_24_gram193_run0Rows.map Grid.ofRows
private theorem box19941_24_gram193_run0_eq : (box19941_24_gram183_right.bind (run row19941Orientation.signs 32 0x80949062605292b150b1b25184b0b98021303210b26560b49174b0738073b6a7908790769184b97487b370b38073a65321536052653264b153b150b19781b671b341403184b0213063206120321074baa3b7a5b487b381b371b370b3b07361532153b652605254b153b143b150b1b251b341b731b031)) = box19941_24_gram193_run0 := by decide +kernel

private def box19941_24_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram193_run0.bind (run row19941Orientation.signs 27 0x80949062605292b150b1b25184b0b98021303210b26560b49174b0738073b6a7908790769184b97487b370b38073a653215360526532))).map Grid.toRows)
private def box19941_24_gram193_run32 : Option (Grid 12) := box19941_24_gram193_run32Rows.map Grid.ofRows
private theorem box19941_24_gram193_run32_eq : (box19941_24_gram193_run0.bind (run row19941Orientation.signs 27 0x80949062605292b150b1b25184b0b98021303210b26560b49174b0738073b6a7908790769184b97487b370b38073a653215360526532)) = box19941_24_gram193_run32 := by decide +kernel

private theorem box19941_24_gram193_run : box19941_24_gram183_right.bind (run row19941Orientation.signs 59 0x80949062605292b150b1b25184b0b98021303210b26560b49174b0738073b6a7908790769184b97487b370b38073a65321536052653264b153b150b19781b671b341403184b0213063206120321074baa3b7a5b487b381b371b370b3b07361532153b652605254b153b143b150b1b251b341b731b031) = box19941_24_gram193_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x80949062605292b150b1b25184b0b98021303210b26560b49174b0738073b6a7908790769184b97487b370b38073a65321536052653264b153b150b19781b671b341403184b0213063206120321074baa3b7a5b487b381b371b370b3b07361532153b652605254b153b143b150b1b251b341b731b031 box19941_24_gram193_run0_eq (box19941_24_gram193_run32_eq)

def box19941_24_gram193 : Tree 12 := .close 59 0x80949062605292b150b1b25184b0b98021303210b26560b49174b0738073b6a7908790769184b97487b370b38073a65321536052653264b153b150b19781b671b341403184b0213063206120321074baa3b7a5b487b381b371b370b3b07361532153b652605254b153b143b150b1b251b341b731b031
private theorem box19941_24_gram193_checked : box19941_24_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram183_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram193_run (by decide +kernel)

def box19941_24_gram183 : Tree 12 := .split 8 0xb0737081b341435187b381b354b1b341 1 11 (83406183512805) box19941_24_gram184 box19941_24_gram193
private theorem box19941_24_gram183_checked : box19941_24_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram171_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram183_run box19941_24_gram183_left_eq box19941_24_gram183_right_eq box19941_24_gram184_checked box19941_24_gram193_checked

def box19941_24_gram171 : Tree 12 := .split 2 0xb731b031 4 11 (49315370295797) box19941_24_gram172 box19941_24_gram183
private theorem box19941_24_gram171_checked : box19941_24_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram170_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram171_run box19941_24_gram171_left_eq box19941_24_gram171_right_eq box19941_24_gram172_checked box19941_24_gram183_checked

private def box19941_24_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram170_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram194_run0 : Option (Grid 12) := box19941_24_gram194_run0Rows.map Grid.ofRows
private theorem box19941_24_gram194_run0_eq : (box19941_24_gram170_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram194_run0 := by decide +kernel

private theorem box19941_24_gram194_run : box19941_24_gram170_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram194_run0 :=
  box19941_24_gram194_run0_eq

def box19941_24_gram194 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram194_checked : box19941_24_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram170_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram194_run (by decide +kernel)

def box19941_24_gram170 : Tree 12 := .split 0 0x0 1 11 (94769787918475) box19941_24_gram171 box19941_24_gram194
theorem box19941_24_gram170_checked : box19941_24_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram169_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram170_run box19941_24_gram170_left_eq box19941_24_gram170_right_eq box19941_24_gram171_checked box19941_24_gram194_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
