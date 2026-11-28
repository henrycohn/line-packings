module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30658 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30658_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30658Pattern row30658Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box30658_1_start : Option (Grid 12) := box30658_1_startRows.map Grid.ofRows
private theorem box30658_1_start_eq : (some (angleStart row30658Pattern row30658Cuts (205265626766245, 206004498580110))) = box30658_1_start := by decide +kernel

private def box30658_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_1_start.bind (run row30658Orientation.signs 32 0x98535381984153218130312032b721b7b2a69586b386918631866185b17581757194917498636372716280612130321032b7a28791b6b2a621a63186a1856185b175a17581758265719471b2213032b721b7a287528791b6b2a6b375b1753175826571946052a287528791b673856385618581759765826576ba75ba52ba53b853a8a2b782b7b2a652a6b9867586b386538686b581b586a5))).map Grid.toRows)
private def box30658_1_gram0_run0 : Option (Grid 12) := box30658_1_gram0_run0Rows.map Grid.ofRows
private theorem box30658_1_gram0_run0_eq : (box30658_1_start.bind (run row30658Orientation.signs 32 0x98535381984153218130312032b721b7b2a69586b386918631866185b17581757194917498636372716280612130321032b7a28791b6b2a621a63186a1856185b175a17581758265719471b2213032b721b7a287528791b6b2a6b375b1753175826571946052a287528791b673856385618581759765826576ba75ba52ba53b853a8a2b782b7b2a652a6b9867586b386538686b581b586a5)) = box30658_1_gram0_run0 := by decide +kernel

private def box30658_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_1_gram0_run0.bind (run row30658Orientation.signs 32 0x98535381984153218130312032b721b7b2a69586b386918631866185b17581757194917498636372716280612130321032b7a28791b6b2a621a63186a1856185b175a17581758265719471b2213032b721b7a287528791b6))).map Grid.toRows)
private def box30658_1_gram0_run32 : Option (Grid 12) := box30658_1_gram0_run32Rows.map Grid.ofRows
private theorem box30658_1_gram0_run32_eq : (box30658_1_gram0_run0.bind (run row30658Orientation.signs 32 0x98535381984153218130312032b721b7b2a69586b386918631866185b17581757194917498636372716280612130321032b7a28791b6b2a621a63186a1856185b175a17581758265719471b2213032b721b7a287528791b6)) = box30658_1_gram0_run32 := by decide +kernel

private def box30658_1_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_1_gram0_run32.bind (run row30658Orientation.signs 12 0x98535381984153218130312032b721b7b2a69586b3869186))).map Grid.toRows)
private def box30658_1_gram0_run64 : Option (Grid 12) := box30658_1_gram0_run64Rows.map Grid.ofRows
private theorem box30658_1_gram0_run64_eq : (box30658_1_gram0_run32.bind (run row30658Orientation.signs 12 0x98535381984153218130312032b721b7b2a69586b3869186)) = box30658_1_gram0_run64 := by decide +kernel

private theorem box30658_1_gram0_run : box30658_1_start.bind (run row30658Orientation.signs 76 0x98535381984153218130312032b721b7b2a69586b386918631866185b17581757194917498636372716280612130321032b7a28791b6b2a621a63186a1856185b175a17581758265719471b2213032b721b7a287528791b6b2a6b375b1753175826571946052a287528791b673856385618581759765826576ba75ba52ba53b853a8a2b782b7b2a652a6b9867586b386538686b581b586a5) = box30658_1_gram0_run64 :=
  run_from_eq row30658Orientation.signs 32 44 0x98535381984153218130312032b721b7b2a69586b386918631866185b17581757194917498636372716280612130321032b7a28791b6b2a621a63186a1856185b175a17581758265719471b2213032b721b7a287528791b6b2a6b375b1753175826571946052a287528791b673856385618581759765826576ba75ba52ba53b853a8a2b782b7b2a652a6b9867586b386538686b581b586a5 box30658_1_gram0_run0_eq (run_from_eq row30658Orientation.signs 32 12 0x98535381984153218130312032b721b7b2a69586b386918631866185b17581757194917498636372716280612130321032b7a28791b6b2a621a63186a1856185b175a17581758265719471b2213032b721b7a287528791b6 box30658_1_gram0_run32_eq (box30658_1_gram0_run64_eq))

def box30658_1_gram0 : Tree 12 := .close 76 0x98535381984153218130312032b721b7b2a69586b386918631866185b17581757194917498636372716280612130321032b7a28791b6b2a621a63186a1856185b175a17581758265719471b2213032b721b7a287528791b6b2a6b375b1753175826571946052a287528791b673856385618581759765826576ba75ba52ba53b853a8a2b782b7b2a652a6b9867586b386538686b581b586a5
private theorem box30658_1_gram0_checked : box30658_1_gram0.checkToFrom row30658Orientation.signs (fun _ => false) box30658_1_start = true :=
  Tree.checkToFrom_close_eq box30658_1_gram0_run (by decide +kernel)

def box30658_1 : CoherenceTree 12 := .box box30658_1_gram0

theorem box30658_1_checked : box30658_1.withAngles row30658Pattern row30658Orientation.signs row30658Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30658Pattern) (s := row30658Orientation.signs) (cuts := row30658Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box30658_1_gram0)
    box30658_1_start_eq box30658_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
