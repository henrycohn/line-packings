module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

/-! # Gram checks for row 19941 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_5_gram98_run : box19941_5_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram2_right

private def box19941_5_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram2_right 0 0 1 11 (63442039038289) false).map Grid.toRows)
private def box19941_5_gram98_left : Option (Grid 12) := box19941_5_gram98_leftRows.map Grid.ofRows
private theorem box19941_5_gram98_left_eq : splitChild? row19941Orientation.signs box19941_5_gram2_right 0 0 1 11 (63442039038289) false = box19941_5_gram98_left := by decide +kernel

private def box19941_5_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram2_right 0 0 1 11 (63442039038289) true).map Grid.toRows)
private def box19941_5_gram98_right : Option (Grid 12) := box19941_5_gram98_rightRows.map Grid.ofRows
private theorem box19941_5_gram98_right_eq : splitChild? row19941Orientation.signs box19941_5_gram2_right 0 0 1 11 (63442039038289) true = box19941_5_gram98_right := by decide +kernel

private def box19941_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram98_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_5_gram99_run0 : Option (Grid 12) := box19941_5_gram99_run0Rows.map Grid.ofRows
private theorem box19941_5_gram99_run0_eq : (box19941_5_gram98_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_5_gram99_run0 := by decide +kernel

private theorem box19941_5_gram99_run : box19941_5_gram98_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_5_gram99_run0 :=
  box19941_5_gram99_run0_eq

private def box19941_5_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram99_run0 0 0 3 11 (-157744806918971) false).map Grid.toRows)
private def box19941_5_gram99_left : Option (Grid 12) := box19941_5_gram99_leftRows.map Grid.ofRows
private theorem box19941_5_gram99_left_eq : splitChild? row19941Orientation.signs box19941_5_gram99_run0 0 0 3 11 (-157744806918971) false = box19941_5_gram99_left := by decide +kernel

private def box19941_5_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram99_run0 0 0 3 11 (-157744806918971) true).map Grid.toRows)
private def box19941_5_gram99_right : Option (Grid 12) := box19941_5_gram99_rightRows.map Grid.ofRows
private theorem box19941_5_gram99_right_eq : splitChild? row19941Orientation.signs box19941_5_gram99_run0 0 0 3 11 (-157744806918971) true = box19941_5_gram99_right := by decide +kernel

private def box19941_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram99_left.bind (run row19941Orientation.signs 12 0x105353626532502121303210215353626375754174bab731))).map Grid.toRows)
private def box19941_5_gram100_run0 : Option (Grid 12) := box19941_5_gram100_run0Rows.map Grid.ofRows
private theorem box19941_5_gram100_run0_eq : (box19941_5_gram99_left.bind (run row19941Orientation.signs 12 0x105353626532502121303210215353626375754174bab731)) = box19941_5_gram100_run0 := by decide +kernel

private theorem box19941_5_gram100_run : box19941_5_gram99_left.bind (run row19941Orientation.signs 12 0x105353626532502121303210215353626375754174bab731) = box19941_5_gram100_run0 :=
  box19941_5_gram100_run0_eq

def box19941_5_gram100 : Tree 12 := .close 12 0x105353626532502121303210215353626375754174bab731
private theorem box19941_5_gram100_checked : box19941_5_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram99_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram100_run (by decide +kernel)

private theorem box19941_5_gram101_run : box19941_5_gram99_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram99_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram99_right

private def box19941_5_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram99_right 0 0 4 11 (157744806918971) false).map Grid.toRows)
private def box19941_5_gram101_left : Option (Grid 12) := box19941_5_gram101_leftRows.map Grid.ofRows
private theorem box19941_5_gram101_left_eq : splitChild? row19941Orientation.signs box19941_5_gram99_right 0 0 4 11 (157744806918971) false = box19941_5_gram101_left := by decide +kernel

private def box19941_5_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram99_right 0 0 4 11 (157744806918971) true).map Grid.toRows)
private def box19941_5_gram101_right : Option (Grid 12) := box19941_5_gram101_rightRows.map Grid.ofRows
private theorem box19941_5_gram101_right_eq : splitChild? row19941Orientation.signs box19941_5_gram99_right 0 0 4 11 (157744806918971) true = box19941_5_gram101_right := by decide +kernel

private def box19941_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram101_left.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_5_gram102_run0 : Option (Grid 12) := box19941_5_gram102_run0Rows.map Grid.ofRows
private theorem box19941_5_gram102_run0_eq : (box19941_5_gram101_left.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_5_gram102_run0 := by decide +kernel

private theorem box19941_5_gram102_run : box19941_5_gram101_left.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_5_gram102_run0 :=
  box19941_5_gram102_run0_eq

private def box19941_5_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram102_run0 0 0 1 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram102_left : Option (Grid 12) := box19941_5_gram102_leftRows.map Grid.ofRows
private theorem box19941_5_gram102_left_eq : splitChild? row19941Orientation.signs box19941_5_gram102_run0 0 0 1 11 (39866347068118) false = box19941_5_gram102_left := by decide +kernel

private def box19941_5_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram102_run0 0 0 1 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram102_right : Option (Grid 12) := box19941_5_gram102_rightRows.map Grid.ofRows
private theorem box19941_5_gram102_right_eq : splitChild? row19941Orientation.signs box19941_5_gram102_run0 0 0 1 11 (39866347068118) true = box19941_5_gram102_right := by decide +kernel

private def box19941_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram102_left.bind (run row19941Orientation.signs 32 0x63756532637565326375653275b443b774b5637575b470b1b7a1b671b94175ba74ba74b5a1b491b4b073b652b0527532a5b154b172b170b1b7a1b251b051b731))).map Grid.toRows)
private def box19941_5_gram103_run0 : Option (Grid 12) := box19941_5_gram103_run0Rows.map Grid.ofRows
private theorem box19941_5_gram103_run0_eq : (box19941_5_gram102_left.bind (run row19941Orientation.signs 32 0x63756532637565326375653275b443b774b5637575b470b1b7a1b671b94175ba74ba74b5a1b491b4b073b652b0527532a5b154b172b170b1b7a1b251b051b731)) = box19941_5_gram103_run0 := by decide +kernel

private theorem box19941_5_gram103_run : box19941_5_gram102_left.bind (run row19941Orientation.signs 32 0x63756532637565326375653275b443b774b5637575b470b1b7a1b671b94175ba74ba74b5a1b491b4b073b652b0527532a5b154b172b170b1b7a1b251b051b731) = box19941_5_gram103_run0 :=
  box19941_5_gram103_run0_eq

private def box19941_5_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram103_run0 0 0 3 11 (-134169114948801) false).map Grid.toRows)
private def box19941_5_gram103_left : Option (Grid 12) := box19941_5_gram103_leftRows.map Grid.ofRows
private theorem box19941_5_gram103_left_eq : splitChild? row19941Orientation.signs box19941_5_gram103_run0 0 0 3 11 (-134169114948801) false = box19941_5_gram103_left := by decide +kernel

private def box19941_5_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram103_run0 0 0 3 11 (-134169114948801) true).map Grid.toRows)
private def box19941_5_gram103_right : Option (Grid 12) := box19941_5_gram103_rightRows.map Grid.ofRows
private theorem box19941_5_gram103_right_eq : splitChild? row19941Orientation.signs box19941_5_gram103_run0 0 0 3 11 (-134169114948801) true = box19941_5_gram103_right := by decide +kernel

private def box19941_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram103_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731))).map Grid.toRows)
private def box19941_5_gram104_run0 : Option (Grid 12) := box19941_5_gram104_run0Rows.map Grid.ofRows
private theorem box19941_5_gram104_run0_eq : (box19941_5_gram103_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731)) = box19941_5_gram104_run0 := by decide +kernel

private theorem box19941_5_gram104_run : box19941_5_gram103_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731) = box19941_5_gram104_run0 :=
  box19941_5_gram104_run0_eq

def box19941_5_gram104 : Tree 12 := .close 5 0xb1a7a1b471b3b173b731
private theorem box19941_5_gram104_checked : box19941_5_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram103_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram104_run (by decide +kernel)

private def box19941_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram103_right.bind (run row19941Orientation.signs 32 0x643063b8b69864986098849690768695b975976590b195419031b68093b8649891b7b987849686959785938586759765b05260526532954132406430b21095b785b791b742766375976575b42153b643b0526052653272b1b941954150413240643091b74276637597656052653240b1b7a1b9419541504132406430b21095b691b6427674b5b675637575b4976487b371b3b07384536153b6436152b0526052653272b170b140b1b7a150416430b21085b774b542b5637575b487b371b3b073b0526052653270b140b1b7a15041b210637571b3b073653243b140b1b031))).map Grid.toRows)
private def box19941_5_gram105_run0 : Option (Grid 12) := box19941_5_gram105_run0Rows.map Grid.ofRows
private theorem box19941_5_gram105_run0_eq : (box19941_5_gram103_right.bind (run row19941Orientation.signs 32 0x643063b8b69864986098849690768695b975976590b195419031b68093b8649891b7b987849686959785938586759765b05260526532954132406430b21095b785b791b742766375976575b42153b643b0526052653272b1b941954150413240643091b74276637597656052653240b1b7a1b9419541504132406430b21095b691b6427674b5b675637575b4976487b371b3b07384536153b6436152b0526052653272b170b140b1b7a150416430b21085b774b542b5637575b487b371b3b073b0526052653270b140b1b7a15041b210637571b3b073653243b140b1b031)) = box19941_5_gram105_run0 := by decide +kernel

private def box19941_5_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram105_run0.bind (run row19941Orientation.signs 32 0x643063b8b69864986098849690768695b975976590b195419031b68093b8649891b7b987849686959785938586759765b05260526532954132406430b21095b785b791b742766375976575b42153b643b0526052653272b1b941954150413240643091b74276637597656052653240b1b7a1b9419541504132406430b21095b691b6427674b5b675637575b4976487b371b3b07384536153b6436152b052))).map Grid.toRows)
private def box19941_5_gram105_run32 : Option (Grid 12) := box19941_5_gram105_run32Rows.map Grid.ofRows
private theorem box19941_5_gram105_run32_eq : (box19941_5_gram105_run0.bind (run row19941Orientation.signs 32 0x643063b8b69864986098849690768695b975976590b195419031b68093b8649891b7b987849686959785938586759765b05260526532954132406430b21095b785b791b742766375976575b42153b643b0526052653272b1b941954150413240643091b74276637597656052653240b1b7a1b9419541504132406430b21095b691b6427674b5b675637575b4976487b371b3b07384536153b6436152b052)) = box19941_5_gram105_run32 := by decide +kernel

private def box19941_5_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram105_run32.bind (run row19941Orientation.signs 32 0x643063b8b69864986098849690768695b975976590b195419031b68093b8649891b7b987849686959785938586759765b05260526532954132406430b21095b785b791b742766375976575b42153b643b0526052653272b1b94195415041))).map Grid.toRows)
private def box19941_5_gram105_run64 : Option (Grid 12) := box19941_5_gram105_run64Rows.map Grid.ofRows
private theorem box19941_5_gram105_run64_eq : (box19941_5_gram105_run32.bind (run row19941Orientation.signs 32 0x643063b8b69864986098849690768695b975976590b195419031b68093b8649891b7b987849686959785938586759765b05260526532954132406430b21095b785b791b742766375976575b42153b643b0526052653272b1b94195415041)) = box19941_5_gram105_run64 := by decide +kernel

private def box19941_5_gram105_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram105_run64.bind (run row19941Orientation.signs 15 0x643063b8b69864986098849690768695b975976590b195419031b68093b8))).map Grid.toRows)
private def box19941_5_gram105_run96 : Option (Grid 12) := box19941_5_gram105_run96Rows.map Grid.ofRows
private theorem box19941_5_gram105_run96_eq : (box19941_5_gram105_run64.bind (run row19941Orientation.signs 15 0x643063b8b69864986098849690768695b975976590b195419031b68093b8)) = box19941_5_gram105_run96 := by decide +kernel

private theorem box19941_5_gram105_run : box19941_5_gram103_right.bind (run row19941Orientation.signs 111 0x643063b8b69864986098849690768695b975976590b195419031b68093b8649891b7b987849686959785938586759765b05260526532954132406430b21095b785b791b742766375976575b42153b643b0526052653272b1b941954150413240643091b74276637597656052653240b1b7a1b9419541504132406430b21095b691b6427674b5b675637575b4976487b371b3b07384536153b6436152b0526052653272b170b140b1b7a150416430b21085b774b542b5637575b487b371b3b073b0526052653270b140b1b7a15041b210637571b3b073653243b140b1b031) = box19941_5_gram105_run96 :=
  run_from_eq row19941Orientation.signs 32 79 0x643063b8b69864986098849690768695b975976590b195419031b68093b8649891b7b987849686959785938586759765b05260526532954132406430b21095b785b791b742766375976575b42153b643b0526052653272b1b941954150413240643091b74276637597656052653240b1b7a1b9419541504132406430b21095b691b6427674b5b675637575b4976487b371b3b07384536153b6436152b0526052653272b170b140b1b7a150416430b21085b774b542b5637575b487b371b3b073b0526052653270b140b1b7a15041b210637571b3b073653243b140b1b031 box19941_5_gram105_run0_eq (run_from_eq row19941Orientation.signs 32 47 0x643063b8b69864986098849690768695b975976590b195419031b68093b8649891b7b987849686959785938586759765b05260526532954132406430b21095b785b791b742766375976575b42153b643b0526052653272b1b941954150413240643091b74276637597656052653240b1b7a1b9419541504132406430b21095b691b6427674b5b675637575b4976487b371b3b07384536153b6436152b052 box19941_5_gram105_run32_eq (run_from_eq row19941Orientation.signs 32 15 0x643063b8b69864986098849690768695b975976590b195419031b68093b8649891b7b987849686959785938586759765b05260526532954132406430b21095b785b791b742766375976575b42153b643b0526052653272b1b94195415041 box19941_5_gram105_run64_eq (box19941_5_gram105_run96_eq)))

def box19941_5_gram105 : Tree 12 := .close 111 0x643063b8b69864986098849690768695b975976590b195419031b68093b8649891b7b987849686959785938586759765b05260526532954132406430b21095b785b791b742766375976575b42153b643b0526052653272b1b941954150413240643091b74276637597656052653240b1b7a1b9419541504132406430b21095b691b6427674b5b675637575b4976487b371b3b07384536153b6436152b0526052653272b170b140b1b7a150416430b21085b774b542b5637575b487b371b3b073b0526052653270b140b1b7a15041b210637571b3b073653243b140b1b031
private theorem box19941_5_gram105_checked : box19941_5_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram103_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram105_run (by decide +kernel)

def box19941_5_gram103 : Tree 12 := .split 32 0x63756532637565326375653275b443b774b5637575b470b1b7a1b671b94175ba74ba74b5a1b491b4b073b652b0527532a5b154b172b170b1b7a1b251b051b731 3 11 (-134169114948801) box19941_5_gram104 box19941_5_gram105
private theorem box19941_5_gram103_checked : box19941_5_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram102_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram103_run box19941_5_gram103_left_eq box19941_5_gram103_right_eq box19941_5_gram104_checked box19941_5_gram105_checked

private def box19941_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram102_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_5_gram106_run0 : Option (Grid 12) := box19941_5_gram106_run0Rows.map Grid.ofRows
private theorem box19941_5_gram106_run0_eq : (box19941_5_gram102_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731)) = box19941_5_gram106_run0 := by decide +kernel

private theorem box19941_5_gram106_run : box19941_5_gram102_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731) = box19941_5_gram106_run0 :=
  box19941_5_gram106_run0_eq

def box19941_5_gram106 : Tree 12 := .close 8 0xba71b74174ba71baa1b4b7a474b1b731
private theorem box19941_5_gram106_checked : box19941_5_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram102_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram106_run (by decide +kernel)

def box19941_5_gram102 : Tree 12 := .split 2 0x74baa1b4 1 11 (39866347068118) box19941_5_gram103 box19941_5_gram106
private theorem box19941_5_gram102_checked : box19941_5_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram101_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram102_run box19941_5_gram102_left_eq box19941_5_gram102_right_eq box19941_5_gram103_checked box19941_5_gram106_checked

private def box19941_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram101_right.bind (run row19941Orientation.signs 7 0x84b074ba54b1b051b731a1b4b1a4))).map Grid.toRows)
private def box19941_5_gram107_run0 : Option (Grid 12) := box19941_5_gram107_run0Rows.map Grid.ofRows
private theorem box19941_5_gram107_run0_eq : (box19941_5_gram101_right.bind (run row19941Orientation.signs 7 0x84b074ba54b1b051b731a1b4b1a4)) = box19941_5_gram107_run0 := by decide +kernel

private theorem box19941_5_gram107_run : box19941_5_gram101_right.bind (run row19941Orientation.signs 7 0x84b074ba54b1b051b731a1b4b1a4) = box19941_5_gram107_run0 :=
  box19941_5_gram107_run0_eq

private def box19941_5_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram107_run0 0 0 3 11 (-134169114948801) false).map Grid.toRows)
private def box19941_5_gram107_left : Option (Grid 12) := box19941_5_gram107_leftRows.map Grid.ofRows
private theorem box19941_5_gram107_left_eq : splitChild? row19941Orientation.signs box19941_5_gram107_run0 0 0 3 11 (-134169114948801) false = box19941_5_gram107_left := by decide +kernel

private def box19941_5_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram107_run0 0 0 3 11 (-134169114948801) true).map Grid.toRows)
private def box19941_5_gram107_right : Option (Grid 12) := box19941_5_gram107_rightRows.map Grid.ofRows
private theorem box19941_5_gram107_right_eq : splitChild? row19941Orientation.signs box19941_5_gram107_run0 0 0 3 11 (-134169114948801) true = box19941_5_gram107_right := by decide +kernel

private def box19941_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram107_left.bind (run row19941Orientation.signs 17 0x817481738143437274524271725175418470874074ba71ba708487b3425343b1b731))).map Grid.toRows)
private def box19941_5_gram108_run0 : Option (Grid 12) := box19941_5_gram108_run0Rows.map Grid.ofRows
private theorem box19941_5_gram108_run0_eq : (box19941_5_gram107_left.bind (run row19941Orientation.signs 17 0x817481738143437274524271725175418470874074ba71ba708487b3425343b1b731)) = box19941_5_gram108_run0 := by decide +kernel

private theorem box19941_5_gram108_run : box19941_5_gram107_left.bind (run row19941Orientation.signs 17 0x817481738143437274524271725175418470874074ba71ba708487b3425343b1b731) = box19941_5_gram108_run0 :=
  box19941_5_gram108_run0_eq

def box19941_5_gram108 : Tree 12 := .close 17 0x817481738143437274524271725175418470874074ba71ba708487b3425343b1b731
private theorem box19941_5_gram108_checked : box19941_5_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram107_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram108_run (by decide +kernel)

private def box19941_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram107_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3))).map Grid.toRows)
private def box19941_5_gram109_run0 : Option (Grid 12) := box19941_5_gram109_run0Rows.map Grid.ofRows
private theorem box19941_5_gram109_run0_eq : (box19941_5_gram107_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3)) = box19941_5_gram109_run0 := by decide +kernel

private theorem box19941_5_gram109_run : box19941_5_gram107_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3) = box19941_5_gram109_run0 :=
  box19941_5_gram109_run0_eq

private def box19941_5_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram109_run0 0 0 4 11 (181320498889141) false).map Grid.toRows)
private def box19941_5_gram109_left : Option (Grid 12) := box19941_5_gram109_leftRows.map Grid.ofRows
private theorem box19941_5_gram109_left_eq : splitChild? row19941Orientation.signs box19941_5_gram109_run0 0 0 4 11 (181320498889141) false = box19941_5_gram109_left := by decide +kernel

private def box19941_5_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram109_run0 0 0 4 11 (181320498889141) true).map Grid.toRows)
private def box19941_5_gram109_right : Option (Grid 12) := box19941_5_gram109_rightRows.map Grid.ofRows
private theorem box19941_5_gram109_right_eq : splitChild? row19941Orientation.signs box19941_5_gram109_run0 0 0 4 11 (181320498889141) true = box19941_5_gram109_right := by decide +kernel

private def box19941_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram109_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4))).map Grid.toRows)
private def box19941_5_gram110_run0 : Option (Grid 12) := box19941_5_gram110_run0Rows.map Grid.ofRows
private theorem box19941_5_gram110_run0_eq : (box19941_5_gram109_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4)) = box19941_5_gram110_run0 := by decide +kernel

private theorem box19941_5_gram110_run : box19941_5_gram109_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4) = box19941_5_gram110_run0 :=
  box19941_5_gram110_run0_eq

def box19941_5_gram110 : Tree 12 := .close 5 0xb783b7a1874074baa1b4
private theorem box19941_5_gram110_checked : box19941_5_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram109_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram110_run (by decide +kernel)

private def box19941_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram109_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_5_gram111_run0 : Option (Grid 12) := box19941_5_gram111_run0Rows.map Grid.ofRows
private theorem box19941_5_gram111_run0_eq : (box19941_5_gram109_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_5_gram111_run0 := by decide +kernel

private theorem box19941_5_gram111_run : box19941_5_gram109_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_5_gram111_run0 :=
  box19941_5_gram111_run0_eq

def box19941_5_gram111 : Tree 12 := .close 1 0xb084
private theorem box19941_5_gram111_checked : box19941_5_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram109_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram111_run (by decide +kernel)

def box19941_5_gram109 : Tree 12 := .split 4 0x84b0b073708487b3 4 11 (181320498889141) box19941_5_gram110 box19941_5_gram111
private theorem box19941_5_gram109_checked : box19941_5_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram107_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram109_run box19941_5_gram109_left_eq box19941_5_gram109_right_eq box19941_5_gram110_checked box19941_5_gram111_checked

def box19941_5_gram107 : Tree 12 := .split 7 0x84b074ba54b1b051b731a1b4b1a4 3 11 (-134169114948801) box19941_5_gram108 box19941_5_gram109
private theorem box19941_5_gram107_checked : box19941_5_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram101_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram107_run box19941_5_gram107_left_eq box19941_5_gram107_right_eq box19941_5_gram108_checked box19941_5_gram109_checked

def box19941_5_gram101 : Tree 12 := .split 0 0x0 4 11 (157744806918971) box19941_5_gram102 box19941_5_gram107
private theorem box19941_5_gram101_checked : box19941_5_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram99_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram101_run box19941_5_gram101_left_eq box19941_5_gram101_right_eq box19941_5_gram102_checked box19941_5_gram107_checked

def box19941_5_gram99 : Tree 12 := .split 1 0x54b1 3 11 (-157744806918971) box19941_5_gram100 box19941_5_gram101
private theorem box19941_5_gram99_checked : box19941_5_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram98_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram99_run box19941_5_gram99_left_eq box19941_5_gram99_right_eq box19941_5_gram100_checked box19941_5_gram101_checked

private def box19941_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram98_right.bind (run row19941Orientation.signs 5 0x74bab74174bab051b731))).map Grid.toRows)
private def box19941_5_gram112_run0 : Option (Grid 12) := box19941_5_gram112_run0Rows.map Grid.ofRows
private theorem box19941_5_gram112_run0_eq : (box19941_5_gram98_right.bind (run row19941Orientation.signs 5 0x74bab74174bab051b731)) = box19941_5_gram112_run0 := by decide +kernel

private theorem box19941_5_gram112_run : box19941_5_gram98_right.bind (run row19941Orientation.signs 5 0x74bab74174bab051b731) = box19941_5_gram112_run0 :=
  box19941_5_gram112_run0_eq

private def box19941_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram112_run0 0 0 3 11 (-157744806918971) false).map Grid.toRows)
private def box19941_5_gram112_left : Option (Grid 12) := box19941_5_gram112_leftRows.map Grid.ofRows
private theorem box19941_5_gram112_left_eq : splitChild? row19941Orientation.signs box19941_5_gram112_run0 0 0 3 11 (-157744806918971) false = box19941_5_gram112_left := by decide +kernel

private def box19941_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram112_run0 0 0 3 11 (-157744806918971) true).map Grid.toRows)
private def box19941_5_gram112_right : Option (Grid 12) := box19941_5_gram112_rightRows.map Grid.ofRows
private theorem box19941_5_gram112_right_eq : splitChild? row19941Orientation.signs box19941_5_gram112_run0 0 0 3 11 (-157744806918971) true = box19941_5_gram112_right := by decide +kernel

private def box19941_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram112_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_5_gram113_run0 : Option (Grid 12) := box19941_5_gram113_run0Rows.map Grid.ofRows
private theorem box19941_5_gram113_run0_eq : (box19941_5_gram112_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_5_gram113_run0 := by decide +kernel

private theorem box19941_5_gram113_run : box19941_5_gram112_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_5_gram113_run0 :=
  box19941_5_gram113_run0_eq

def box19941_5_gram113 : Tree 12 := .close 1 0xb031
private theorem box19941_5_gram113_checked : box19941_5_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram112_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram113_run (by decide +kernel)

private def box19941_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram112_right.bind (run row19941Orientation.signs 5 0xb073708484b087b381b3))).map Grid.toRows)
private def box19941_5_gram114_run0 : Option (Grid 12) := box19941_5_gram114_run0Rows.map Grid.ofRows
private theorem box19941_5_gram114_run0_eq : (box19941_5_gram112_right.bind (run row19941Orientation.signs 5 0xb073708484b087b381b3)) = box19941_5_gram114_run0 := by decide +kernel

private theorem box19941_5_gram114_run : box19941_5_gram112_right.bind (run row19941Orientation.signs 5 0xb073708484b087b381b3) = box19941_5_gram114_run0 :=
  box19941_5_gram114_run0_eq

private def box19941_5_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram114_run0 0 0 4 11 (157744806918971) false).map Grid.toRows)
private def box19941_5_gram114_left : Option (Grid 12) := box19941_5_gram114_leftRows.map Grid.ofRows
private theorem box19941_5_gram114_left_eq : splitChild? row19941Orientation.signs box19941_5_gram114_run0 0 0 4 11 (157744806918971) false = box19941_5_gram114_left := by decide +kernel

private def box19941_5_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram114_run0 0 0 4 11 (157744806918971) true).map Grid.toRows)
private def box19941_5_gram114_right : Option (Grid 12) := box19941_5_gram114_rightRows.map Grid.ofRows
private theorem box19941_5_gram114_right_eq : splitChild? row19941Orientation.signs box19941_5_gram114_run0 0 0 4 11 (157744806918971) true = box19941_5_gram114_right := by decide +kernel

private def box19941_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram114_left.bind (run row19941Orientation.signs 7 0x74b1b47174ba71bab1a7a1b4b741))).map Grid.toRows)
private def box19941_5_gram115_run0 : Option (Grid 12) := box19941_5_gram115_run0Rows.map Grid.ofRows
private theorem box19941_5_gram115_run0_eq : (box19941_5_gram114_left.bind (run row19941Orientation.signs 7 0x74b1b47174ba71bab1a7a1b4b741)) = box19941_5_gram115_run0 := by decide +kernel

private theorem box19941_5_gram115_run : box19941_5_gram114_left.bind (run row19941Orientation.signs 7 0x74b1b47174ba71bab1a7a1b4b741) = box19941_5_gram115_run0 :=
  box19941_5_gram115_run0_eq

def box19941_5_gram115 : Tree 12 := .close 7 0x74b1b47174ba71bab1a7a1b4b741
private theorem box19941_5_gram115_checked : box19941_5_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram114_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram115_run (by decide +kernel)

private def box19941_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram114_right.bind (run row19941Orientation.signs 6 0x71baa1b4b7a4b783874184b0))).map Grid.toRows)
private def box19941_5_gram116_run0 : Option (Grid 12) := box19941_5_gram116_run0Rows.map Grid.ofRows
private theorem box19941_5_gram116_run0_eq : (box19941_5_gram114_right.bind (run row19941Orientation.signs 6 0x71baa1b4b7a4b783874184b0)) = box19941_5_gram116_run0 := by decide +kernel

private theorem box19941_5_gram116_run : box19941_5_gram114_right.bind (run row19941Orientation.signs 6 0x71baa1b4b7a4b783874184b0) = box19941_5_gram116_run0 :=
  box19941_5_gram116_run0_eq

def box19941_5_gram116 : Tree 12 := .close 6 0x71baa1b4b7a4b783874184b0
private theorem box19941_5_gram116_checked : box19941_5_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram114_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram116_run (by decide +kernel)

def box19941_5_gram114 : Tree 12 := .split 5 0xb073708484b087b381b3 4 11 (157744806918971) box19941_5_gram115 box19941_5_gram116
private theorem box19941_5_gram114_checked : box19941_5_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram112_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram114_run box19941_5_gram114_left_eq box19941_5_gram114_right_eq box19941_5_gram115_checked box19941_5_gram116_checked

def box19941_5_gram112 : Tree 12 := .split 5 0x74bab74174bab051b731 3 11 (-157744806918971) box19941_5_gram113 box19941_5_gram114
private theorem box19941_5_gram112_checked : box19941_5_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram98_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram112_run box19941_5_gram112_left_eq box19941_5_gram112_right_eq box19941_5_gram113_checked box19941_5_gram114_checked

def box19941_5_gram98 : Tree 12 := .split 0 0x0 1 11 (63442039038289) box19941_5_gram99 box19941_5_gram112
theorem box19941_5_gram98_checked : box19941_5_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram98_run box19941_5_gram98_left_eq box19941_5_gram98_right_eq box19941_5_gram99_checked box19941_5_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
