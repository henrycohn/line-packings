module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_23_gram164_run : box19941_23_gram163_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram163_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram163_left

private def box19941_23_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram163_left 0 0 3 11 (-132472997651292) false).map Grid.toRows)
private def box19941_23_gram164_left : Option (Grid 12) := box19941_23_gram164_leftRows.map Grid.ofRows
private theorem box19941_23_gram164_left_eq : splitChild? row19941Orientation.signs box19941_23_gram163_left 0 0 3 11 (-132472997651292) false = box19941_23_gram164_left := by decide +kernel

private def box19941_23_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram163_left 0 0 3 11 (-132472997651292) true).map Grid.toRows)
private def box19941_23_gram164_right : Option (Grid 12) := box19941_23_gram164_rightRows.map Grid.ofRows
private theorem box19941_23_gram164_right_eq : splitChild? row19941Orientation.signs box19941_23_gram163_left 0 0 3 11 (-132472997651292) true = box19941_23_gram164_right := by decide +kernel

private def box19941_23_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram164_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_23_gram165_run0 : Option (Grid 12) := box19941_23_gram165_run0Rows.map Grid.ofRows
private theorem box19941_23_gram165_run0_eq : (box19941_23_gram164_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_23_gram165_run0 := by decide +kernel

private theorem box19941_23_gram165_run : box19941_23_gram164_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_23_gram165_run0 :=
  box19941_23_gram165_run0_eq

def box19941_23_gram165 : Tree 12 := .close 1 0xb031
private theorem box19941_23_gram165_checked : box19941_23_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram164_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram165_run (by decide +kernel)

private def box19941_23_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram164_right.bind (run row19941Orientation.signs 11 0x657163206120605250b170818173b073708187b381b3))).map Grid.toRows)
private def box19941_23_gram166_run0 : Option (Grid 12) := box19941_23_gram166_run0Rows.map Grid.ofRows
private theorem box19941_23_gram166_run0_eq : (box19941_23_gram164_right.bind (run row19941Orientation.signs 11 0x657163206120605250b170818173b073708187b381b3)) = box19941_23_gram166_run0 := by decide +kernel

private theorem box19941_23_gram166_run : box19941_23_gram164_right.bind (run row19941Orientation.signs 11 0x657163206120605250b170818173b073708187b381b3) = box19941_23_gram166_run0 :=
  box19941_23_gram166_run0_eq

private def box19941_23_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram166_run0 0 0 1 11 (82972851789725) false).map Grid.toRows)
private def box19941_23_gram166_left : Option (Grid 12) := box19941_23_gram166_leftRows.map Grid.ofRows
private theorem box19941_23_gram166_left_eq : splitChild? row19941Orientation.signs box19941_23_gram166_run0 0 0 1 11 (82972851789725) false = box19941_23_gram166_left := by decide +kernel

private def box19941_23_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram166_run0 0 0 1 11 (82972851789725) true).map Grid.toRows)
private def box19941_23_gram166_right : Option (Grid 12) := box19941_23_gram166_rightRows.map Grid.ofRows
private theorem box19941_23_gram166_right_eq : splitChild? row19941Orientation.signs box19941_23_gram166_run0 0 0 1 11 (82972851789725) true = box19941_23_gram166_right := by decide +kernel

private def box19941_23_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram166_left.bind (run row19941Orientation.signs 7 0x63206052653250b1b073b051b731))).map Grid.toRows)
private def box19941_23_gram167_run0 : Option (Grid 12) := box19941_23_gram167_run0Rows.map Grid.ofRows
private theorem box19941_23_gram167_run0_eq : (box19941_23_gram166_left.bind (run row19941Orientation.signs 7 0x63206052653250b1b073b051b731)) = box19941_23_gram167_run0 := by decide +kernel

private theorem box19941_23_gram167_run : box19941_23_gram166_left.bind (run row19941Orientation.signs 7 0x63206052653250b1b073b051b731) = box19941_23_gram167_run0 :=
  box19941_23_gram167_run0_eq

private def box19941_23_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram167_run0 0 0 4 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram167_left : Option (Grid 12) := box19941_23_gram167_leftRows.map Grid.ofRows
private theorem box19941_23_gram167_left_eq : splitChild? row19941Orientation.signs box19941_23_gram167_run0 0 0 4 11 (37428029159914) false = box19941_23_gram167_left := by decide +kernel

private def box19941_23_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram167_run0 0 0 4 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram167_right : Option (Grid 12) := box19941_23_gram167_rightRows.map Grid.ofRows
private theorem box19941_23_gram167_right_eq : splitChild? row19941Orientation.signs box19941_23_gram167_run0 0 0 4 11 (37428029159914) true = box19941_23_gram167_right := by decide +kernel

private def box19941_23_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram167_left.bind (run row19941Orientation.signs 32 0x80949062605265329231503184b060b49384918481a3b0a380a3215353419041a031403184b064b02130321043bab6a79184a8b3b0a380a3b671a341a8b3a1b3a0b3b7a32153a043a6714351a051a34153414031612043baa5b4a3b4a1b454b143b184b0))).map Grid.toRows)
private def box19941_23_gram168_run0 : Option (Grid 12) := box19941_23_gram168_run0Rows.map Grid.ofRows
private theorem box19941_23_gram168_run0_eq : (box19941_23_gram167_left.bind (run row19941Orientation.signs 32 0x80949062605265329231503184b060b49384918481a3b0a380a3215353419041a031403184b064b02130321043bab6a79184a8b3b0a380a3b671a341a8b3a1b3a0b3b7a32153a043a6714351a051a34153414031612043baa5b4a3b4a1b454b143b184b0)) = box19941_23_gram168_run0 := by decide +kernel

private def box19941_23_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram168_run0.bind (run row19941Orientation.signs 18 0x80949062605265329231503184b060b49384918481a3b0a380a3215353419041a0314031))).map Grid.toRows)
private def box19941_23_gram168_run32 : Option (Grid 12) := box19941_23_gram168_run32Rows.map Grid.ofRows
private theorem box19941_23_gram168_run32_eq : (box19941_23_gram168_run0.bind (run row19941Orientation.signs 18 0x80949062605265329231503184b060b49384918481a3b0a380a3215353419041a0314031)) = box19941_23_gram168_run32 := by decide +kernel

private theorem box19941_23_gram168_run : box19941_23_gram167_left.bind (run row19941Orientation.signs 50 0x80949062605265329231503184b060b49384918481a3b0a380a3215353419041a031403184b064b02130321043bab6a79184a8b3b0a380a3b671a341a8b3a1b3a0b3b7a32153a043a6714351a051a34153414031612043baa5b4a3b4a1b454b143b184b0) = box19941_23_gram168_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x80949062605265329231503184b060b49384918481a3b0a380a3215353419041a031403184b064b02130321043bab6a79184a8b3b0a380a3b671a341a8b3a1b3a0b3b7a32153a043a6714351a051a34153414031612043baa5b4a3b4a1b454b143b184b0 box19941_23_gram168_run0_eq (box19941_23_gram168_run32_eq)

def box19941_23_gram168 : Tree 12 := .close 50 0x80949062605265329231503184b060b49384918481a3b0a380a3215353419041a031403184b064b02130321043bab6a79184a8b3b0a380a3b671a341a8b3a1b3a0b3b7a32153a043a6714351a051a34153414031612043baa5b4a3b4a1b454b143b184b0
private theorem box19941_23_gram168_checked : box19941_23_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram167_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram168_run (by decide +kernel)

private def box19941_23_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram167_right.bind (run row19941Orientation.signs 32 0xb6a7a63060b4b67164b06120b6a760b4b67164b0a6306120b6a760b464b0a630b6a760b464b0a630b6a7a0b4a8b3b671a3414031a6714351a051612043baa5b4a1b454b1))).map Grid.toRows)
private def box19941_23_gram169_run0 : Option (Grid 12) := box19941_23_gram169_run0Rows.map Grid.ofRows
private theorem box19941_23_gram169_run0_eq : (box19941_23_gram167_right.bind (run row19941Orientation.signs 32 0xb6a7a63060b4b67164b06120b6a760b4b67164b0a6306120b6a760b464b0a630b6a760b464b0a630b6a7a0b4a8b3b671a3414031a6714351a051612043baa5b4a1b454b1)) = box19941_23_gram169_run0 := by decide +kernel

private def box19941_23_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram169_run0.bind (run row19941Orientation.signs 2 0xb6a7a630))).map Grid.toRows)
private def box19941_23_gram169_run32 : Option (Grid 12) := box19941_23_gram169_run32Rows.map Grid.ofRows
private theorem box19941_23_gram169_run32_eq : (box19941_23_gram169_run0.bind (run row19941Orientation.signs 2 0xb6a7a630)) = box19941_23_gram169_run32 := by decide +kernel

private theorem box19941_23_gram169_run : box19941_23_gram167_right.bind (run row19941Orientation.signs 34 0xb6a7a63060b4b67164b06120b6a760b4b67164b0a6306120b6a760b464b0a630b6a760b464b0a630b6a7a0b4a8b3b671a3414031a6714351a051612043baa5b4a1b454b1) = box19941_23_gram169_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xb6a7a63060b4b67164b06120b6a760b4b67164b0a6306120b6a760b464b0a630b6a760b464b0a630b6a7a0b4a8b3b671a3414031a6714351a051612043baa5b4a1b454b1 box19941_23_gram169_run0_eq (box19941_23_gram169_run32_eq)

private def box19941_23_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram169_run32 0 0 3 11 (-124802233206689) false).map Grid.toRows)
private def box19941_23_gram169_left : Option (Grid 12) := box19941_23_gram169_leftRows.map Grid.ofRows
private theorem box19941_23_gram169_left_eq : splitChild? row19941Orientation.signs box19941_23_gram169_run32 0 0 3 11 (-124802233206689) false = box19941_23_gram169_left := by decide +kernel

private def box19941_23_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram169_run32 0 0 3 11 (-124802233206689) true).map Grid.toRows)
private def box19941_23_gram169_right : Option (Grid 12) := box19941_23_gram169_rightRows.map Grid.ofRows
private theorem box19941_23_gram169_right_eq : splitChild? row19941Orientation.signs box19941_23_gram169_run32 0 0 3 11 (-124802233206689) true = box19941_23_gram169_right := by decide +kernel

private def box19941_23_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram169_left.bind (run row19941Orientation.signs 32 0x4098809480a39062927197617261a0519041403184b0618043ba61b460b486949184a8b380a371838173605250b19781b671a341403184b064b0612043bab6a7a0b460b4a8b387b381b380a3b073a3b143b1a0b1b671b731b031))).map Grid.toRows)
private def box19941_23_gram170_run0 : Option (Grid 12) := box19941_23_gram170_run0Rows.map Grid.ofRows
private theorem box19941_23_gram170_run0_eq : (box19941_23_gram169_left.bind (run row19941Orientation.signs 32 0x4098809480a39062927197617261a0519041403184b0618043ba61b460b486949184a8b380a371838173605250b19781b671a341403184b064b0612043bab6a7a0b460b4a8b387b381b380a3b073a3b143b1a0b1b671b731b031)) = box19941_23_gram170_run0 := by decide +kernel

private def box19941_23_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram170_run0.bind (run row19941Orientation.signs 13 0x4098809480a39062927197617261a0519041403184b0618043ba))).map Grid.toRows)
private def box19941_23_gram170_run32 : Option (Grid 12) := box19941_23_gram170_run32Rows.map Grid.ofRows
private theorem box19941_23_gram170_run32_eq : (box19941_23_gram170_run0.bind (run row19941Orientation.signs 13 0x4098809480a39062927197617261a0519041403184b0618043ba)) = box19941_23_gram170_run32 := by decide +kernel

private theorem box19941_23_gram170_run : box19941_23_gram169_left.bind (run row19941Orientation.signs 45 0x4098809480a39062927197617261a0519041403184b0618043ba61b460b486949184a8b380a371838173605250b19781b671a341403184b064b0612043bab6a7a0b460b4a8b387b381b380a3b073a3b143b1a0b1b671b731b031) = box19941_23_gram170_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x4098809480a39062927197617261a0519041403184b0618043ba61b460b486949184a8b380a371838173605250b19781b671a341403184b064b0612043bab6a7a0b460b4a8b387b381b380a3b073a3b143b1a0b1b671b731b031 box19941_23_gram170_run0_eq (box19941_23_gram170_run32_eq)

def box19941_23_gram170 : Tree 12 := .close 45 0x4098809480a39062927197617261a0519041403184b0618043ba61b460b486949184a8b380a371838173605250b19781b671a341403184b064b0612043bab6a7a0b460b4a8b387b381b380a3b073a3b143b1a0b1b671b731b031
private theorem box19941_23_gram170_checked : box19941_23_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram169_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram170_run (by decide +kernel)

private def box19941_23_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram169_right.bind (run row19941Orientation.signs 25 0xb6a786947183817384b064b0a630b6a760b480a3b671a051a63063206120a0b460b4605250b1403143baa8b387b381b3b073))).map Grid.toRows)
private def box19941_23_gram171_run0 : Option (Grid 12) := box19941_23_gram171_run0Rows.map Grid.ofRows
private theorem box19941_23_gram171_run0_eq : (box19941_23_gram169_right.bind (run row19941Orientation.signs 25 0xb6a786947183817384b064b0a630b6a760b480a3b671a051a63063206120a0b460b4605250b1403143baa8b387b381b3b073)) = box19941_23_gram171_run0 := by decide +kernel

private theorem box19941_23_gram171_run : box19941_23_gram169_right.bind (run row19941Orientation.signs 25 0xb6a786947183817384b064b0a630b6a760b480a3b671a051a63063206120a0b460b4605250b1403143baa8b387b381b3b073) = box19941_23_gram171_run0 :=
  box19941_23_gram171_run0_eq

private def box19941_23_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram171_run0 0 0 4 11 (43121131988640) false).map Grid.toRows)
private def box19941_23_gram171_left : Option (Grid 12) := box19941_23_gram171_leftRows.map Grid.ofRows
private theorem box19941_23_gram171_left_eq : splitChild? row19941Orientation.signs box19941_23_gram171_run0 0 0 4 11 (43121131988640) false = box19941_23_gram171_left := by decide +kernel

private def box19941_23_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram171_run0 0 0 4 11 (43121131988640) true).map Grid.toRows)
private def box19941_23_gram171_right : Option (Grid 12) := box19941_23_gram171_rightRows.map Grid.ofRows
private theorem box19941_23_gram171_right_eq : splitChild? row19941Orientation.signs box19941_23_gram171_run0 0 0 4 11 (43121131988640) true = box19941_23_gram171_right := by decide +kernel

private def box19941_23_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram171_left.bind (run row19941Orientation.signs 32 0x908480a390626052653250b140b1927197617261b051a051a3414031a8b084b063b043b061b0b63061b460b49184b054b0a380a35062a051a3415031403184b064b0b6802130321060b4b054a8b3b0a380a32153506297814351a051a34153414031b68043baa5b4a3b4a1b460b48694918454b143b184b064b0b680))).map Grid.toRows)
private def box19941_23_gram172_run0 : Option (Grid 12) := box19941_23_gram172_run0Rows.map Grid.ofRows
private theorem box19941_23_gram172_run0_eq : (box19941_23_gram171_left.bind (run row19941Orientation.signs 32 0x908480a390626052653250b140b1927197617261b051a051a3414031a8b084b063b043b061b0b63061b460b49184b054b0a380a35062a051a3415031403184b064b0b6802130321060b4b054a8b3b0a380a32153506297814351a051a34153414031b68043baa5b4a3b4a1b460b48694918454b143b184b064b0b680)) = box19941_23_gram172_run0 := by decide +kernel

private def box19941_23_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram172_run0.bind (run row19941Orientation.signs 30 0x908480a390626052653250b140b1927197617261b051a051a3414031a8b084b063b043b061b0b63061b460b49184b054b0a380a35062a051a3415031))).map Grid.toRows)
private def box19941_23_gram172_run32 : Option (Grid 12) := box19941_23_gram172_run32Rows.map Grid.ofRows
private theorem box19941_23_gram172_run32_eq : (box19941_23_gram172_run0.bind (run row19941Orientation.signs 30 0x908480a390626052653250b140b1927197617261b051a051a3414031a8b084b063b043b061b0b63061b460b49184b054b0a380a35062a051a3415031)) = box19941_23_gram172_run32 := by decide +kernel

private theorem box19941_23_gram172_run : box19941_23_gram171_left.bind (run row19941Orientation.signs 62 0x908480a390626052653250b140b1927197617261b051a051a3414031a8b084b063b043b061b0b63061b460b49184b054b0a380a35062a051a3415031403184b064b0b6802130321060b4b054a8b3b0a380a32153506297814351a051a34153414031b68043baa5b4a3b4a1b460b48694918454b143b184b064b0b680) = box19941_23_gram172_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x908480a390626052653250b140b1927197617261b051a051a3414031a8b084b063b043b061b0b63061b460b49184b054b0a380a35062a051a3415031403184b064b0b6802130321060b4b054a8b3b0a380a32153506297814351a051a34153414031b68043baa5b4a3b4a1b460b48694918454b143b184b064b0b680 box19941_23_gram172_run0_eq (box19941_23_gram172_run32_eq)

def box19941_23_gram172 : Tree 12 := .close 62 0x908480a390626052653250b140b1927197617261b051a051a3414031a8b084b063b043b061b0b63061b460b49184b054b0a380a35062a051a3415031403184b064b0b6802130321060b4b054a8b3b0a380a32153506297814351a051a34153414031b68043baa5b4a3b4a1b460b48694918454b143b184b064b0b680
private theorem box19941_23_gram172_checked : box19941_23_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram171_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram172_run (by decide +kernel)

private def box19941_23_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram171_right.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b630637561b460b49184b05450626532978184b064b0b68060b486949184b05480a35062403184b064b0b680b6a7637560b48694a8b380a34351a051a341403164b0b680a63075ba43baa5b4a1b4a0b48694653254b184b064b0b680))).map Grid.toRows)
private def box19941_23_gram173_run0 : Option (Grid 12) := box19941_23_gram173_run0Rows.map Grid.ofRows
private theorem box19941_23_gram173_run0_eq : (box19941_23_gram171_right.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b630637561b460b49184b05450626532978184b064b0b68060b486949184b05480a35062403184b064b0b680b6a7637560b48694a8b380a34351a051a341403164b0b680a63075ba43baa5b4a1b4a0b48694653254b184b064b0b680)) = box19941_23_gram173_run0 := by decide +kernel

private def box19941_23_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram173_run0.bind (run row19941Orientation.signs 20 0x8094906292719761726161b0b630637561b460b49184b05450626532978184b064b0b68060b48694))).map Grid.toRows)
private def box19941_23_gram173_run32 : Option (Grid 12) := box19941_23_gram173_run32Rows.map Grid.ofRows
private theorem box19941_23_gram173_run32_eq : (box19941_23_gram173_run0.bind (run row19941Orientation.signs 20 0x8094906292719761726161b0b630637561b460b49184b05450626532978184b064b0b68060b48694)) = box19941_23_gram173_run32 := by decide +kernel

private theorem box19941_23_gram173_run : box19941_23_gram171_right.bind (run row19941Orientation.signs 52 0x8094906292719761726161b0b630637561b460b49184b05450626532978184b064b0b68060b486949184b05480a35062403184b064b0b680b6a7637560b48694a8b380a34351a051a341403164b0b680a63075ba43baa5b4a1b4a0b48694653254b184b064b0b680) = box19941_23_gram173_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x8094906292719761726161b0b630637561b460b49184b05450626532978184b064b0b68060b486949184b05480a35062403184b064b0b680b6a7637560b48694a8b380a34351a051a341403164b0b680a63075ba43baa5b4a1b4a0b48694653254b184b064b0b680 box19941_23_gram173_run0_eq (box19941_23_gram173_run32_eq)

def box19941_23_gram173 : Tree 12 := .close 52 0x8094906292719761726161b0b630637561b460b49184b05450626532978184b064b0b68060b486949184b05480a35062403184b064b0b680b6a7637560b48694a8b380a34351a051a341403164b0b680a63075ba43baa5b4a1b4a0b48694653254b184b064b0b680
private theorem box19941_23_gram173_checked : box19941_23_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram171_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram173_run (by decide +kernel)

def box19941_23_gram171 : Tree 12 := .split 25 0xb6a786947183817384b064b0a630b6a760b480a3b671a051a63063206120a0b460b4605250b1403143baa8b387b381b3b073 4 11 (43121131988640) box19941_23_gram172 box19941_23_gram173
private theorem box19941_23_gram171_checked : box19941_23_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram169_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram171_run box19941_23_gram171_left_eq box19941_23_gram171_right_eq box19941_23_gram172_checked box19941_23_gram173_checked

def box19941_23_gram169 : Tree 12 := .split 34 0xb6a7a63060b4b67164b06120b6a760b4b67164b0a6306120b6a760b464b0a630b6a760b464b0a630b6a7a0b4a8b3b671a3414031a6714351a051612043baa5b4a1b454b1 3 11 (-124802233206689) box19941_23_gram170 box19941_23_gram171
private theorem box19941_23_gram169_checked : box19941_23_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram167_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram169_run box19941_23_gram169_left_eq box19941_23_gram169_right_eq box19941_23_gram170_checked box19941_23_gram171_checked

def box19941_23_gram167 : Tree 12 := .split 7 0x63206052653250b1b073b051b731 4 11 (37428029159914) box19941_23_gram168 box19941_23_gram169
private theorem box19941_23_gram167_checked : box19941_23_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram166_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram167_run box19941_23_gram167_left_eq box19941_23_gram167_right_eq box19941_23_gram168_checked box19941_23_gram169_checked

private def box19941_23_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram166_right.bind (run row19941Orientation.signs 32 0x809480a3906292b1403184b0b9802130321043ba9076b26560b49174a8b3a0b3807321539781b671b2519041a031b6a791a4b974a97487a374a37183a653615260526532a5b150b1a341403164b021306320321074ba43baa1b4a1b381b370b3b0732153a043b6526052653253b143b150b1b671b251b731b031))).map Grid.toRows)
private def box19941_23_gram174_run0 : Option (Grid 12) := box19941_23_gram174_run0Rows.map Grid.ofRows
private theorem box19941_23_gram174_run0_eq : (box19941_23_gram166_right.bind (run row19941Orientation.signs 32 0x809480a3906292b1403184b0b9802130321043ba9076b26560b49174a8b3a0b3807321539781b671b2519041a031b6a791a4b974a97487a374a37183a653615260526532a5b150b1a341403164b021306320321074ba43baa1b4a1b381b370b3b0732153a043b6526052653253b143b150b1b671b251b731b031)) = box19941_23_gram174_run0 := by decide +kernel

private def box19941_23_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram174_run0.bind (run row19941Orientation.signs 29 0x809480a3906292b1403184b0b9802130321043ba9076b26560b49174a8b3a0b3807321539781b671b2519041a031b6a791a4b974a97487a374a3))).map Grid.toRows)
private def box19941_23_gram174_run32 : Option (Grid 12) := box19941_23_gram174_run32Rows.map Grid.ofRows
private theorem box19941_23_gram174_run32_eq : (box19941_23_gram174_run0.bind (run row19941Orientation.signs 29 0x809480a3906292b1403184b0b9802130321043ba9076b26560b49174a8b3a0b3807321539781b671b2519041a031b6a791a4b974a97487a374a3)) = box19941_23_gram174_run32 := by decide +kernel

private theorem box19941_23_gram174_run : box19941_23_gram166_right.bind (run row19941Orientation.signs 61 0x809480a3906292b1403184b0b9802130321043ba9076b26560b49174a8b3a0b3807321539781b671b2519041a031b6a791a4b974a97487a374a37183a653615260526532a5b150b1a341403164b021306320321074ba43baa1b4a1b381b370b3b0732153a043b6526052653253b143b150b1b671b251b731b031) = box19941_23_gram174_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x809480a3906292b1403184b0b9802130321043ba9076b26560b49174a8b3a0b3807321539781b671b2519041a031b6a791a4b974a97487a374a37183a653615260526532a5b150b1a341403164b021306320321074ba43baa1b4a1b381b370b3b0732153a043b6526052653253b143b150b1b671b251b731b031 box19941_23_gram174_run0_eq (box19941_23_gram174_run32_eq)

def box19941_23_gram174 : Tree 12 := .close 61 0x809480a3906292b1403184b0b9802130321043ba9076b26560b49174a8b3a0b3807321539781b671b2519041a031b6a791a4b974a97487a374a37183a653615260526532a5b150b1a341403164b021306320321074ba43baa1b4a1b381b370b3b0732153a043b6526052653253b143b150b1b671b251b731b031
private theorem box19941_23_gram174_checked : box19941_23_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram166_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram174_run (by decide +kernel)

def box19941_23_gram166 : Tree 12 := .split 11 0x657163206120605250b170818173b073708187b381b3 1 11 (82972851789725) box19941_23_gram167 box19941_23_gram174
private theorem box19941_23_gram166_checked : box19941_23_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram164_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram166_run box19941_23_gram166_left_eq box19941_23_gram166_right_eq box19941_23_gram167_checked box19941_23_gram174_checked

def box19941_23_gram164 : Tree 12 := .split 0 0x0 3 11 (-132472997651292) box19941_23_gram165 box19941_23_gram166
theorem box19941_23_gram164_checked : box19941_23_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram163_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram164_run box19941_23_gram164_left_eq box19941_23_gram164_right_eq box19941_23_gram165_checked box19941_23_gram166_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
