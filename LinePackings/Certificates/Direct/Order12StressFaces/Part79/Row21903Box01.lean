module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21903 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21903_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21903Pattern row21903Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box21903_1_start : Option (Grid 12) := box21903_1_startRows.map Grid.ofRows
private theorem box21903_1_start_eq : (some (angleStart row21903Pattern row21903Cuts (205265626766245, 206004498580110))) = box21903_1_start := by decide +kernel

private def box21903_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_1_start.bind (run row21903Orientation.signs 32 0xa06460a2a042a690a290a640a24040a992a64296a09490a260a2a05194a092a0a6909460a12040a9a094215360a2a05194a09460a120321060a940a9a094215390a25371a05194a092a021303210a1542153a05150212130321054bab4a5a1542130321054bab4a57385215354b1321054ba92a6a096b4a5b1752153a06254b1b781946021303210))).map Grid.toRows)
private def box21903_1_gram0_run0 : Option (Grid 12) := box21903_1_gram0_run0Rows.map Grid.ofRows
private theorem box21903_1_gram0_run0_eq : (box21903_1_start.bind (run row21903Orientation.signs 32 0xa06460a2a042a690a290a640a24040a992a64296a09490a260a2a05194a092a0a6909460a12040a9a094215360a2a05194a09460a120321060a940a9a094215390a25371a05194a092a021303210a1542153a05150212130321054bab4a5a1542130321054bab4a57385215354b1321054ba92a6a096b4a5b1752153a06254b1b781946021303210)) = box21903_1_gram0_run0 := by decide +kernel

private def box21903_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_1_gram0_run0.bind (run row21903Orientation.signs 32 0xa06460a2a042a690a290a640a24040a992a64296a09490a260a2a05194a092a0a6909460a12040a9a094215360a2a05194a09460a120321060a940a9a094215390a25371a05194a0))).map Grid.toRows)
private def box21903_1_gram0_run32 : Option (Grid 12) := box21903_1_gram0_run32Rows.map Grid.ofRows
private theorem box21903_1_gram0_run32_eq : (box21903_1_gram0_run0.bind (run row21903Orientation.signs 32 0xa06460a2a042a690a290a640a24040a992a64296a09490a260a2a05194a092a0a6909460a12040a9a094215360a2a05194a09460a120321060a940a9a094215390a25371a05194a0)) = box21903_1_gram0_run32 := by decide +kernel

private def box21903_1_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_1_gram0_run32.bind (run row21903Orientation.signs 4 0xa06460a2a042a690))).map Grid.toRows)
private def box21903_1_gram0_run64 : Option (Grid 12) := box21903_1_gram0_run64Rows.map Grid.ofRows
private theorem box21903_1_gram0_run64_eq : (box21903_1_gram0_run32.bind (run row21903Orientation.signs 4 0xa06460a2a042a690)) = box21903_1_gram0_run64 := by decide +kernel

private theorem box21903_1_gram0_run : box21903_1_start.bind (run row21903Orientation.signs 68 0xa06460a2a042a690a290a640a24040a992a64296a09490a260a2a05194a092a0a6909460a12040a9a094215360a2a05194a09460a120321060a940a9a094215390a25371a05194a092a021303210a1542153a05150212130321054bab4a5a1542130321054bab4a57385215354b1321054ba92a6a096b4a5b1752153a06254b1b781946021303210) = box21903_1_gram0_run64 :=
  run_from_eq row21903Orientation.signs 32 36 0xa06460a2a042a690a290a640a24040a992a64296a09490a260a2a05194a092a0a6909460a12040a9a094215360a2a05194a09460a120321060a940a9a094215390a25371a05194a092a021303210a1542153a05150212130321054bab4a5a1542130321054bab4a57385215354b1321054ba92a6a096b4a5b1752153a06254b1b781946021303210 box21903_1_gram0_run0_eq (run_from_eq row21903Orientation.signs 32 4 0xa06460a2a042a690a290a640a24040a992a64296a09490a260a2a05194a092a0a6909460a12040a9a094215360a2a05194a09460a120321060a940a9a094215390a25371a05194a0 box21903_1_gram0_run32_eq (box21903_1_gram0_run64_eq))

def box21903_1_gram0 : Tree 12 := .close 68 0xa06460a2a042a690a290a640a24040a992a64296a09490a260a2a05194a092a0a6909460a12040a9a094215360a2a05194a09460a120321060a940a9a094215390a25371a05194a092a021303210a1542153a05150212130321054bab4a5a1542130321054bab4a57385215354b1321054ba92a6a096b4a5b1752153a06254b1b781946021303210
private theorem box21903_1_gram0_checked : box21903_1_gram0.checkToFrom row21903Orientation.signs (fun _ => false) box21903_1_start = true :=
  Tree.checkToFrom_close_eq box21903_1_gram0_run (by decide +kernel)

def box21903_1 : CoherenceTree 12 := .box box21903_1_gram0

theorem box21903_1_checked : box21903_1.withAngles row21903Pattern row21903Orientation.signs row21903Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21903Pattern) (s := row21903Orientation.signs) (cuts := row21903Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box21903_1_gram0)
    box21903_1_start_eq box21903_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
