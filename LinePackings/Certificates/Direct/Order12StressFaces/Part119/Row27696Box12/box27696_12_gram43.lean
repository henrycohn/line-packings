module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.Bounds

/-! # Gram checks for row 27696 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram31_right.bind (run row27696Orientation.signs 8 0x321052969276a69575ba97b695b6b576))).map Grid.toRows)
private def box27696_12_gram43_run0 : Option (Grid 12) := box27696_12_gram43_run0Rows.map Grid.ofRows
private theorem box27696_12_gram43_run0_eq : (box27696_12_gram31_right.bind (run row27696Orientation.signs 8 0x321052969276a69575ba97b695b6b576)) = box27696_12_gram43_run0 := by decide +kernel

private theorem box27696_12_gram43_run : box27696_12_gram31_right.bind (run row27696Orientation.signs 8 0x321052969276a69575ba97b695b6b576) = box27696_12_gram43_run0 :=
  box27696_12_gram43_run0_eq

private def box27696_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram43_run0 0 0 7 11 (-99428707533044) false).map Grid.toRows)
private def box27696_12_gram43_left : Option (Grid 12) := box27696_12_gram43_leftRows.map Grid.ofRows
private theorem box27696_12_gram43_left_eq : splitChild? row27696Orientation.signs box27696_12_gram43_run0 0 0 7 11 (-99428707533044) false = box27696_12_gram43_left := by decide +kernel

private def box27696_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram43_run0 0 0 7 11 (-99428707533044) true).map Grid.toRows)
private def box27696_12_gram43_right : Option (Grid 12) := box27696_12_gram43_rightRows.map Grid.ofRows
private theorem box27696_12_gram43_right_eq : splitChild? row27696Orientation.signs box27696_12_gram43_run0 0 0 7 11 (-99428707533044) true = box27696_12_gram43_right := by decide +kernel

private def box27696_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram43_left.bind (run row27696Orientation.signs 30 0x97532130321032a973b8b3a8b3a7a28773b882b7b3a7a395213082a9a3b8b398a3869276327673859875985385ba75baa3b8a8b7a6b797b695b6b576))).map Grid.toRows)
private def box27696_12_gram44_run0 : Option (Grid 12) := box27696_12_gram44_run0Rows.map Grid.ofRows
private theorem box27696_12_gram44_run0_eq : (box27696_12_gram43_left.bind (run row27696Orientation.signs 30 0x97532130321032a973b8b3a8b3a7a28773b882b7b3a7a395213082a9a3b8b398a3869276327673859875985385ba75baa3b8a8b7a6b797b695b6b576)) = box27696_12_gram44_run0 := by decide +kernel

private theorem box27696_12_gram44_run : box27696_12_gram43_left.bind (run row27696Orientation.signs 30 0x97532130321032a973b8b3a8b3a7a28773b882b7b3a7a395213082a9a3b8b398a3869276327673859875985385ba75baa3b8a8b7a6b797b695b6b576) = box27696_12_gram44_run0 :=
  box27696_12_gram44_run0_eq

private def box27696_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram44_run0 0 0 6 7 (87858843408970) false).map Grid.toRows)
private def box27696_12_gram44_left : Option (Grid 12) := box27696_12_gram44_leftRows.map Grid.ofRows
private theorem box27696_12_gram44_left_eq : splitChild? row27696Orientation.signs box27696_12_gram44_run0 0 0 6 7 (87858843408970) false = box27696_12_gram44_left := by decide +kernel

private def box27696_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram44_run0 0 0 6 7 (87858843408970) true).map Grid.toRows)
private def box27696_12_gram44_right : Option (Grid 12) := box27696_12_gram44_rightRows.map Grid.ofRows
private theorem box27696_12_gram44_right_eq : splitChild? row27696Orientation.signs box27696_12_gram44_run0 0 0 6 7 (87858843408970) true = box27696_12_gram44_right := by decide +kernel

private def box27696_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram44_left.bind (run row27696Orientation.signs 32 0x52312130532032a9a2879276a3959753a9b2325152315031532150212130321032a982b7a287b27692765276a9b22130321032a982b7a28797b6b29692768276))).map Grid.toRows)
private def box27696_12_gram45_run0 : Option (Grid 12) := box27696_12_gram45_run0Rows.map Grid.ofRows
private theorem box27696_12_gram45_run0_eq : (box27696_12_gram44_left.bind (run row27696Orientation.signs 32 0x52312130532032a9a2879276a3959753a9b2325152315031532150212130321032a982b7a287b27692765276a9b22130321032a982b7a28797b6b29692768276)) = box27696_12_gram45_run0 := by decide +kernel

private theorem box27696_12_gram45_run : box27696_12_gram44_left.bind (run row27696Orientation.signs 32 0x52312130532032a9a2879276a3959753a9b2325152315031532150212130321032a982b7a287b27692765276a9b22130321032a982b7a28797b6b29692768276) = box27696_12_gram45_run0 :=
  box27696_12_gram45_run0_eq

def box27696_12_gram45 : Tree 12 := .close 32 0x52312130532032a9a2879276a3959753a9b2325152315031532150212130321032a982b7a287b27692765276a9b22130321032a982b7a28797b6b29692768276
private theorem box27696_12_gram45_checked : box27696_12_gram45.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box27696_12_gram45_run (by decide +kernel)

private def box27696_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram44_right.bind (run row27696Orientation.signs 14 0x97636372736232512130321063b932b9b39797b69276527621303210))).map Grid.toRows)
private def box27696_12_gram46_run0 : Option (Grid 12) := box27696_12_gram46_run0Rows.map Grid.ofRows
private theorem box27696_12_gram46_run0_eq : (box27696_12_gram44_right.bind (run row27696Orientation.signs 14 0x97636372736232512130321063b932b9b39797b69276527621303210)) = box27696_12_gram46_run0 := by decide +kernel

private theorem box27696_12_gram46_run : box27696_12_gram44_right.bind (run row27696Orientation.signs 14 0x97636372736232512130321063b932b9b39797b69276527621303210) = box27696_12_gram46_run0 :=
  box27696_12_gram46_run0_eq

def box27696_12_gram46 : Tree 12 := .close 14 0x97636372736232512130321063b932b9b39797b69276527621303210
private theorem box27696_12_gram46_checked : box27696_12_gram46.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram46_run (by decide +kernel)

def box27696_12_gram44 : Tree 12 := .split 30 0x97532130321032a973b8b3a8b3a7a28773b882b7b3a7a395213082a9a3b8b398a3869276327673859875985385ba75baa3b8a8b7a6b797b695b6b576 6 7 (87858843408970) box27696_12_gram45 box27696_12_gram46
private theorem box27696_12_gram44_checked : box27696_12_gram44.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram44_run box27696_12_gram44_left_eq box27696_12_gram44_right_eq box27696_12_gram45_checked box27696_12_gram46_checked

private def box27696_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram43_right.bind (run row27696Orientation.signs 15 0x321021303210a28721303210a3b882b78261213032767385618585baa8b7))).map Grid.toRows)
private def box27696_12_gram47_run0 : Option (Grid 12) := box27696_12_gram47_run0Rows.map Grid.ofRows
private theorem box27696_12_gram47_run0_eq : (box27696_12_gram43_right.bind (run row27696Orientation.signs 15 0x321021303210a28721303210a3b882b78261213032767385618585baa8b7)) = box27696_12_gram47_run0 := by decide +kernel

private theorem box27696_12_gram47_run : box27696_12_gram43_right.bind (run row27696Orientation.signs 15 0x321021303210a28721303210a3b882b78261213032767385618585baa8b7) = box27696_12_gram47_run0 :=
  box27696_12_gram47_run0_eq

private def box27696_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram47_run0 0 0 6 7 (87858843408970) false).map Grid.toRows)
private def box27696_12_gram47_left : Option (Grid 12) := box27696_12_gram47_leftRows.map Grid.ofRows
private theorem box27696_12_gram47_left_eq : splitChild? row27696Orientation.signs box27696_12_gram47_run0 0 0 6 7 (87858843408970) false = box27696_12_gram47_left := by decide +kernel

private def box27696_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram47_run0 0 0 6 7 (87858843408970) true).map Grid.toRows)
private def box27696_12_gram47_right : Option (Grid 12) := box27696_12_gram47_rightRows.map Grid.ofRows
private theorem box27696_12_gram47_right_eq : splitChild? row27696Orientation.signs box27696_12_gram47_run0 0 0 6 7 (87858843408970) true = box27696_12_gram47_right := by decide +kernel

private def box27696_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram47_left.bind (run row27696Orientation.signs 32 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a995b6b57691a561a5a3959174a193a1b2b3a2b19271622130321075ba32a995b6b57691a561a5a395b1849174a193a1b2b19271622130321075ba32a995b6b57691a5a395917471622130321075ba32a984a795b6b576a395a1756175a9b271622130321075ba32a9a4b7a28795b6a38671869876b5769276a39561858563a9b2a4b2213085ba75baa6b786b782b742b797b695b6b576b27692763276b176))).map Grid.toRows)
private def box27696_12_gram48_run0 : Option (Grid 12) := box27696_12_gram48_run0Rows.map Grid.ofRows
private theorem box27696_12_gram48_run0_eq : (box27696_12_gram47_left.bind (run row27696Orientation.signs 32 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a995b6b57691a561a5a3959174a193a1b2b3a2b19271622130321075ba32a995b6b57691a561a5a395b1849174a193a1b2b19271622130321075ba32a995b6b57691a5a395917471622130321075ba32a984a795b6b576a395a1756175a9b271622130321075ba32a9a4b7a28795b6a38671869876b5769276a39561858563a9b2a4b2213085ba75baa6b786b782b742b797b695b6b576b27692763276b176)) = box27696_12_gram48_run0 := by decide +kernel

private def box27696_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram48_run0.bind (run row27696Orientation.signs 32 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a995b6b57691a561a5a3959174a193a1b2b3a2b19271622130321075ba32a995b6b57691a561a5a395b1849174a193a1b2b19271622130321075ba32a995b6b57691a5a395917471622130321075ba32a984a795b6b576a395a1756175a9b2))).map Grid.toRows)
private def box27696_12_gram48_run32 : Option (Grid 12) := box27696_12_gram48_run32Rows.map Grid.ofRows
private theorem box27696_12_gram48_run32_eq : (box27696_12_gram48_run0.bind (run row27696Orientation.signs 32 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a995b6b57691a561a5a3959174a193a1b2b3a2b19271622130321075ba32a995b6b57691a561a5a395b1849174a193a1b2b19271622130321075ba32a995b6b57691a5a395917471622130321075ba32a984a795b6b576a395a1756175a9b2)) = box27696_12_gram48_run32 := by decide +kernel

private def box27696_12_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram48_run32.bind (run row27696Orientation.signs 32 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a995b6b57691a561a5a3959174a193a1b2b3a2b19271622130321075ba32a9))).map Grid.toRows)
private def box27696_12_gram48_run64 : Option (Grid 12) := box27696_12_gram48_run64Rows.map Grid.ofRows
private theorem box27696_12_gram48_run64_eq : (box27696_12_gram48_run32.bind (run row27696Orientation.signs 32 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a995b6b57691a561a5a3959174a193a1b2b3a2b19271622130321075ba32a9)) = box27696_12_gram48_run64 := by decide +kernel

private def box27696_12_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram48_run64.bind (run row27696Orientation.signs 17 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba))).map Grid.toRows)
private def box27696_12_gram48_run96 : Option (Grid 12) := box27696_12_gram48_run96Rows.map Grid.ofRows
private theorem box27696_12_gram48_run96_eq : (box27696_12_gram48_run64.bind (run row27696Orientation.signs 17 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba)) = box27696_12_gram48_run96 := by decide +kernel

private theorem box27696_12_gram48_run : box27696_12_gram47_left.bind (run row27696Orientation.signs 113 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a995b6b57691a561a5a3959174a193a1b2b3a2b19271622130321075ba32a995b6b57691a561a5a395b1849174a193a1b2b19271622130321075ba32a995b6b57691a5a395917471622130321075ba32a984a795b6b576a395a1756175a9b271622130321075ba32a9a4b7a28795b6a38671869876b5769276a39561858563a9b2a4b2213085ba75baa6b786b782b742b797b695b6b576b27692763276b176) = box27696_12_gram48_run96 :=
  run_from_eq row27696Orientation.signs 32 81 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a995b6b57691a561a5a3959174a193a1b2b3a2b19271622130321075ba32a995b6b57691a561a5a395b1849174a193a1b2b19271622130321075ba32a995b6b57691a5a395917471622130321075ba32a984a795b6b576a395a1756175a9b271622130321075ba32a9a4b7a28795b6a38671869876b5769276a39561858563a9b2a4b2213085ba75baa6b786b782b742b797b695b6b576b27692763276b176 box27696_12_gram48_run0_eq (run_from_eq row27696Orientation.signs 32 49 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a995b6b57691a561a5a3959174a193a1b2b3a2b19271622130321075ba32a995b6b57691a561a5a395b1849174a193a1b2b19271622130321075ba32a995b6b57691a5a395917471622130321075ba32a984a795b6b576a395a1756175a9b2 box27696_12_gram48_run32_eq (run_from_eq row27696Orientation.signs 32 17 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a995b6b57691a561a5a3959174a193a1b2b3a2b19271622130321075ba32a9 box27696_12_gram48_run64_eq (box27696_12_gram48_run96_eq)))

private def box27696_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram48_run96 0 0 7 11 (-94303963573707) false).map Grid.toRows)
private def box27696_12_gram48_left : Option (Grid 12) := box27696_12_gram48_leftRows.map Grid.ofRows
private theorem box27696_12_gram48_left_eq : splitChild? row27696Orientation.signs box27696_12_gram48_run96 0 0 7 11 (-94303963573707) false = box27696_12_gram48_left := by decide +kernel

private def box27696_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram48_run96 0 0 7 11 (-94303963573707) true).map Grid.toRows)
private def box27696_12_gram48_right : Option (Grid 12) := box27696_12_gram48_rightRows.map Grid.ofRows
private theorem box27696_12_gram48_right_eq : splitChild? row27696Orientation.signs box27696_12_gram48_run96 0 0 7 11 (-94303963573707) true = box27696_12_gram48_right := by decide +kernel

private def box27696_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram48_left.bind (run row27696Orientation.signs 32 0x61b991b6b196b1a561a5a1959174a1939153a9b2a1b2b5a295a2b1927162a652a3523251523153212130321032a9a287a3869276527661a5a395a9b2a1b22130321075ba32a9a3b8a8b7a6b782b797b695b6b576b276))).map Grid.toRows)
private def box27696_12_gram49_run0 : Option (Grid 12) := box27696_12_gram49_run0Rows.map Grid.ofRows
private theorem box27696_12_gram49_run0_eq : (box27696_12_gram48_left.bind (run row27696Orientation.signs 32 0x61b991b6b196b1a561a5a1959174a1939153a9b2a1b2b5a295a2b1927162a652a3523251523153212130321032a9a287a3869276527661a5a395a9b2a1b22130321075ba32a9a3b8a8b7a6b782b797b695b6b576b276)) = box27696_12_gram49_run0 := by decide +kernel

private def box27696_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram49_run0.bind (run row27696Orientation.signs 11 0x61b991b6b196b1a561a5a1959174a1939153a9b2a1b2))).map Grid.toRows)
private def box27696_12_gram49_run32 : Option (Grid 12) := box27696_12_gram49_run32Rows.map Grid.ofRows
private theorem box27696_12_gram49_run32_eq : (box27696_12_gram49_run0.bind (run row27696Orientation.signs 11 0x61b991b6b196b1a561a5a1959174a1939153a9b2a1b2)) = box27696_12_gram49_run32 := by decide +kernel

private theorem box27696_12_gram49_run : box27696_12_gram48_left.bind (run row27696Orientation.signs 43 0x61b991b6b196b1a561a5a1959174a1939153a9b2a1b2b5a295a2b1927162a652a3523251523153212130321032a9a287a3869276527661a5a395a9b2a1b22130321075ba32a9a3b8a8b7a6b782b797b695b6b576b276) = box27696_12_gram49_run32 :=
  run_from_eq row27696Orientation.signs 32 11 0x61b991b6b196b1a561a5a1959174a1939153a9b2a1b2b5a295a2b1927162a652a3523251523153212130321032a9a287a3869276527661a5a395a9b2a1b22130321075ba32a9a3b8a8b7a6b782b797b695b6b576b276 box27696_12_gram49_run0_eq (box27696_12_gram49_run32_eq)

def box27696_12_gram49 : Tree 12 := .close 43 0x61b991b6b196b1a561a5a1959174a1939153a9b2a1b2b5a295a2b1927162a652a3523251523153212130321032a9a287a3869276527661a5a395a9b2a1b22130321075ba32a9a3b8a8b7a6b782b797b695b6b576b276
private theorem box27696_12_gram49_checked : box27696_12_gram49.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box27696_12_gram49_run (by decide +kernel)

private def box27696_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram48_right.bind (run row27696Orientation.signs 32 0x819661a5a19581959174a1938193856398539153a9b2716253212130321085ba63b932a9a3b8a8b7a6b786b797b695b6b576b276527661a5a3959174a193a1b2b1927162b32121303210))).map Grid.toRows)
private def box27696_12_gram50_run0 : Option (Grid 12) := box27696_12_gram50_run0Rows.map Grid.ofRows
private theorem box27696_12_gram50_run0_eq : (box27696_12_gram48_right.bind (run row27696Orientation.signs 32 0x819661a5a19581959174a1938193856398539153a9b2716253212130321085ba63b932a9a3b8a8b7a6b786b797b695b6b576b276527661a5a3959174a193a1b2b1927162b32121303210)) = box27696_12_gram50_run0 := by decide +kernel

private def box27696_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram50_run0.bind (run row27696Orientation.signs 5 0x819661a5a19581959174))).map Grid.toRows)
private def box27696_12_gram50_run32 : Option (Grid 12) := box27696_12_gram50_run32Rows.map Grid.ofRows
private theorem box27696_12_gram50_run32_eq : (box27696_12_gram50_run0.bind (run row27696Orientation.signs 5 0x819661a5a19581959174)) = box27696_12_gram50_run32 := by decide +kernel

private theorem box27696_12_gram50_run : box27696_12_gram48_right.bind (run row27696Orientation.signs 37 0x819661a5a19581959174a1938193856398539153a9b2716253212130321085ba63b932a9a3b8a8b7a6b786b797b695b6b576b276527661a5a3959174a193a1b2b1927162b32121303210) = box27696_12_gram50_run32 :=
  run_from_eq row27696Orientation.signs 32 5 0x819661a5a19581959174a1938193856398539153a9b2716253212130321085ba63b932a9a3b8a8b7a6b786b797b695b6b576b276527661a5a3959174a193a1b2b1927162b32121303210 box27696_12_gram50_run0_eq (box27696_12_gram50_run32_eq)

def box27696_12_gram50 : Tree 12 := .close 37 0x819661a5a19581959174a1938193856398539153a9b2716253212130321085ba63b932a9a3b8a8b7a6b786b797b695b6b576b276527661a5a3959174a193a1b2b1927162b32121303210
private theorem box27696_12_gram50_checked : box27696_12_gram50.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram50_run (by decide +kernel)

def box27696_12_gram48 : Tree 12 := .split 113 0x75ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a9a3b895b6b57691a561a5a3959174a193a1b2b1927162b3212130321075ba32a995b6b57691a561a5a3959174a193a1b2b3a2b19271622130321075ba32a995b6b57691a561a5a395b1849174a193a1b2b19271622130321075ba32a995b6b57691a5a395917471622130321075ba32a984a795b6b576a395a1756175a9b271622130321075ba32a9a4b7a28795b6a38671869876b5769276a39561858563a9b2a4b2213085ba75baa6b786b782b742b797b695b6b576b27692763276b176 7 11 (-94303963573707) box27696_12_gram49 box27696_12_gram50
private theorem box27696_12_gram48_checked : box27696_12_gram48.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram48_run box27696_12_gram48_left_eq box27696_12_gram48_right_eq box27696_12_gram49_checked box27696_12_gram50_checked

private def box27696_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram47_right.bind (run row27696Orientation.signs 32 0x76936372735132512130532032a9a3b8a395a9b2b3a27162325152315031b321532150212130321032a9a287a38692765276b176a3956175a9b27162213075baa6b782b797b695b67186b576b27692763276))).map Grid.toRows)
private def box27696_12_gram51_run0 : Option (Grid 12) := box27696_12_gram51_run0Rows.map Grid.ofRows
private theorem box27696_12_gram51_run0_eq : (box27696_12_gram47_right.bind (run row27696Orientation.signs 32 0x76936372735132512130532032a9a3b8a395a9b2b3a27162325152315031b321532150212130321032a9a287a38692765276b176a3956175a9b27162213075baa6b782b797b695b67186b576b27692763276)) = box27696_12_gram51_run0 := by decide +kernel

private def box27696_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram51_run0.bind (run row27696Orientation.signs 9 0x76936372735132512130532032a9a3b8a395))).map Grid.toRows)
private def box27696_12_gram51_run32 : Option (Grid 12) := box27696_12_gram51_run32Rows.map Grid.ofRows
private theorem box27696_12_gram51_run32_eq : (box27696_12_gram51_run0.bind (run row27696Orientation.signs 9 0x76936372735132512130532032a9a3b8a395)) = box27696_12_gram51_run32 := by decide +kernel

private theorem box27696_12_gram51_run : box27696_12_gram47_right.bind (run row27696Orientation.signs 41 0x76936372735132512130532032a9a3b8a395a9b2b3a27162325152315031b321532150212130321032a9a287a38692765276b176a3956175a9b27162213075baa6b782b797b695b67186b576b27692763276) = box27696_12_gram51_run32 :=
  run_from_eq row27696Orientation.signs 32 9 0x76936372735132512130532032a9a3b8a395a9b2b3a27162325152315031b321532150212130321032a9a287a38692765276b176a3956175a9b27162213075baa6b782b797b695b67186b576b27692763276 box27696_12_gram51_run0_eq (box27696_12_gram51_run32_eq)

def box27696_12_gram51 : Tree 12 := .close 41 0x76936372735132512130532032a9a3b8a395a9b2b3a27162325152315031b321532150212130321032a9a287a38692765276b176a3956175a9b27162213075baa6b782b797b695b67186b576b27692763276
private theorem box27696_12_gram51_checked : box27696_12_gram51.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram51_run (by decide +kernel)

def box27696_12_gram47 : Tree 12 := .split 15 0x321021303210a28721303210a3b882b78261213032767385618585baa8b7 6 7 (87858843408970) box27696_12_gram48 box27696_12_gram51
private theorem box27696_12_gram47_checked : box27696_12_gram47.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box27696_12_gram47_run box27696_12_gram47_left_eq box27696_12_gram47_right_eq box27696_12_gram48_checked box27696_12_gram51_checked

def box27696_12_gram43 : Tree 12 := .split 8 0x321052969276a69575ba97b695b6b576 7 11 (-99428707533044) box27696_12_gram44 box27696_12_gram47
theorem box27696_12_gram43_checked : box27696_12_gram43.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box27696_12_gram43_run box27696_12_gram43_left_eq box27696_12_gram43_right_eq box27696_12_gram44_checked box27696_12_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
