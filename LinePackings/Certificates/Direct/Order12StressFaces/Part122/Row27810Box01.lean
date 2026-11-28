module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27810 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27810_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27810Pattern row27810Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box27810_1_start : Option (Grid 12) := box27810_1_startRows.map Grid.ofRows
private theorem box27810_1_start_eq : (some (angleStart row27810Pattern row27810Cuts (205265626766245, 206004498580110))) = box27810_1_start := by decide +kernel

private def box27810_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_1_start.bind (run row27810Orientation.signs 31 0x7684987487a184a18193987487a184a1819370317395987487a184a15371739581939874764287a184a1537173958193987487a184a186b47094715473a1))).map Grid.toRows)
private def box27810_1_gram0_run0 : Option (Grid 12) := box27810_1_gram0_run0Rows.map Grid.ofRows
private theorem box27810_1_gram0_run0_eq : (box27810_1_start.bind (run row27810Orientation.signs 31 0x7684987487a184a18193987487a184a1819370317395987487a184a15371739581939874764287a184a1537173958193987487a184a186b47094715473a1)) = box27810_1_gram0_run0 := by decide +kernel

private theorem box27810_1_gram0_run : box27810_1_start.bind (run row27810Orientation.signs 31 0x7684987487a184a18193987487a184a1819370317395987487a184a15371739581939874764287a184a1537173958193987487a184a186b47094715473a1) = box27810_1_gram0_run0 :=
  box27810_1_gram0_run0_eq

private def box27810_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_1_gram0_run0 0 0 0 7 (147959573714542) false).map Grid.toRows)
private def box27810_1_gram0_left : Option (Grid 12) := box27810_1_gram0_leftRows.map Grid.ofRows
private theorem box27810_1_gram0_left_eq : splitChild? row27810Orientation.signs box27810_1_gram0_run0 0 0 0 7 (147959573714542) false = box27810_1_gram0_left := by decide +kernel

private def box27810_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_1_gram0_run0 0 0 0 7 (147959573714542) true).map Grid.toRows)
private def box27810_1_gram0_right : Option (Grid 12) := box27810_1_gram0_rightRows.map Grid.ofRows
private theorem box27810_1_gram0_right_eq : splitChild? row27810Orientation.signs box27810_1_gram0_run0 0 0 0 7 (147959573714542) true = box27810_1_gram0_right := by decide +kernel

private def box27810_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_1_gram0_left.bind (run row27810Orientation.signs 8 0x73107395957497537032703132707310))).map Grid.toRows)
private def box27810_1_gram1_run0 : Option (Grid 12) := box27810_1_gram1_run0Rows.map Grid.ofRows
private theorem box27810_1_gram1_run0_eq : (box27810_1_gram0_left.bind (run row27810Orientation.signs 8 0x73107395957497537032703132707310)) = box27810_1_gram1_run0 := by decide +kernel

private theorem box27810_1_gram1_run : box27810_1_gram0_left.bind (run row27810Orientation.signs 8 0x73107395957497537032703132707310) = box27810_1_gram1_run0 :=
  box27810_1_gram1_run0_eq

def box27810_1_gram1 : Tree 12 := .close 8 0x73107395957497537032703132707310
private theorem box27810_1_gram1_checked : box27810_1_gram1.checkToFrom row27810Orientation.signs (fun _ => false) box27810_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box27810_1_gram1_run (by decide +kernel)

private def box27810_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_1_gram0_right.bind (run row27810Orientation.signs 32 0x8642827182302130321086b996b84287218798b64286826598748064819352736072864287a184a1857182719640324082302130321086b996b84287218786a57395439576849874806481939753a653607287a184a18571a371537196408640634082302130632042a773954375709498748064819382738073975360725371407132707320))).map Grid.toRows)
private def box27810_1_gram2_run0 : Option (Grid 12) := box27810_1_gram2_run0Rows.map Grid.ofRows
private theorem box27810_1_gram2_run0_eq : (box27810_1_gram0_right.bind (run row27810Orientation.signs 32 0x8642827182302130321086b996b84287218798b64286826598748064819352736072864287a184a1857182719640324082302130321086b996b84287218786a57395439576849874806481939753a653607287a184a18571a371537196408640634082302130632042a773954375709498748064819382738073975360725371407132707320)) = box27810_1_gram2_run0 := by decide +kernel

private def box27810_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_1_gram2_run0.bind (run row27810Orientation.signs 32 0x8642827182302130321086b996b84287218798b64286826598748064819352736072864287a184a1857182719640324082302130321086b996b84287218786a5739543957684))).map Grid.toRows)
private def box27810_1_gram2_run32 : Option (Grid 12) := box27810_1_gram2_run32Rows.map Grid.ofRows
private theorem box27810_1_gram2_run32_eq : (box27810_1_gram2_run0.bind (run row27810Orientation.signs 32 0x8642827182302130321086b996b84287218798b64286826598748064819352736072864287a184a1857182719640324082302130321086b996b84287218786a5739543957684)) = box27810_1_gram2_run32 := by decide +kernel

private def box27810_1_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_1_gram2_run32.bind (run row27810Orientation.signs 3 0x864282718230))).map Grid.toRows)
private def box27810_1_gram2_run64 : Option (Grid 12) := box27810_1_gram2_run64Rows.map Grid.ofRows
private theorem box27810_1_gram2_run64_eq : (box27810_1_gram2_run32.bind (run row27810Orientation.signs 3 0x864282718230)) = box27810_1_gram2_run64 := by decide +kernel

private theorem box27810_1_gram2_run : box27810_1_gram0_right.bind (run row27810Orientation.signs 67 0x8642827182302130321086b996b84287218798b64286826598748064819352736072864287a184a1857182719640324082302130321086b996b84287218786a57395439576849874806481939753a653607287a184a18571a371537196408640634082302130632042a773954375709498748064819382738073975360725371407132707320) = box27810_1_gram2_run64 :=
  run_from_eq row27810Orientation.signs 32 35 0x8642827182302130321086b996b84287218798b64286826598748064819352736072864287a184a1857182719640324082302130321086b996b84287218786a57395439576849874806481939753a653607287a184a18571a371537196408640634082302130632042a773954375709498748064819382738073975360725371407132707320 box27810_1_gram2_run0_eq (run_from_eq row27810Orientation.signs 32 3 0x8642827182302130321086b996b84287218798b64286826598748064819352736072864287a184a1857182719640324082302130321086b996b84287218786a5739543957684 box27810_1_gram2_run32_eq (box27810_1_gram2_run64_eq))

def box27810_1_gram2 : Tree 12 := .close 67 0x8642827182302130321086b996b84287218798b64286826598748064819352736072864287a184a1857182719640324082302130321086b996b84287218786a57395439576849874806481939753a653607287a184a18571a371537196408640634082302130632042a773954375709498748064819382738073975360725371407132707320
private theorem box27810_1_gram2_checked : box27810_1_gram2.checkToFrom row27810Orientation.signs (fun _ => false) box27810_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box27810_1_gram2_run (by decide +kernel)

def box27810_1_gram0 : Tree 12 := .split 31 0x7684987487a184a18193987487a184a1819370317395987487a184a15371739581939874764287a184a1537173958193987487a184a186b47094715473a1 0 7 (147959573714542) box27810_1_gram1 box27810_1_gram2
private theorem box27810_1_gram0_checked : box27810_1_gram0.checkToFrom row27810Orientation.signs (fun _ => false) box27810_1_start = true :=
  Tree.checkToFrom_split_eq box27810_1_gram0_run box27810_1_gram0_left_eq box27810_1_gram0_right_eq box27810_1_gram1_checked box27810_1_gram2_checked

def box27810_1 : CoherenceTree 12 := .box box27810_1_gram0

theorem box27810_1_checked : box27810_1.withAngles row27810Pattern row27810Orientation.signs row27810Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27810Pattern) (s := row27810Orientation.signs) (cuts := row27810Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box27810_1_gram0)
    box27810_1_start_eq box27810_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
