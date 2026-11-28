module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17459 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17459_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17459Pattern row17459Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box17459_1_start : Option (Grid 12) := box17459_1_startRows.map Grid.ofRows
private theorem box17459_1_start_eq : (some (angleStart row17459Pattern row17459Cuts (204526754952379, 205265626766245))) = box17459_1_start := by decide +kernel

private def box17459_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_1_start.bind (run row17459Orientation.signs 7 0x213040314391b69842539143b082))).map Grid.toRows)
private def box17459_1_gram0_run0 : Option (Grid 12) := box17459_1_gram0_run0Rows.map Grid.ofRows
private theorem box17459_1_gram0_run0_eq : (box17459_1_start.bind (run row17459Orientation.signs 7 0x213040314391b69842539143b082)) = box17459_1_gram0_run0 := by decide +kernel

private theorem box17459_1_gram0_run : box17459_1_start.bind (run row17459Orientation.signs 7 0x213040314391b69842539143b082) = box17459_1_gram0_run0 :=
  box17459_1_gram0_run0_eq

private def box17459_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_1_gram0_run0 0 0 0 5 (106555624480375) false).map Grid.toRows)
private def box17459_1_gram0_left : Option (Grid 12) := box17459_1_gram0_leftRows.map Grid.ofRows
private theorem box17459_1_gram0_left_eq : splitChild? row17459Orientation.signs box17459_1_gram0_run0 0 0 0 5 (106555624480375) false = box17459_1_gram0_left := by decide +kernel

private def box17459_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_1_gram0_run0 0 0 0 5 (106555624480375) true).map Grid.toRows)
private def box17459_1_gram0_right : Option (Grid 12) := box17459_1_gram0_rightRows.map Grid.ofRows
private theorem box17459_1_gram0_right_eq : splitChild? row17459Orientation.signs box17459_1_gram0_run0 0 0 0 5 (106555624480375) true = box17459_1_gram0_right := by decide +kernel

private def box17459_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_1_gram0_left.bind (run row17459Orientation.signs 32 0x90b6b096b6726052b281b690659081302130321082b7b2879083805387b250626052b091b28165902150513021303210b287905387b2506265902150513021303210b2878095905387625062659076502150513021303210905350626590905350626590))).map Grid.toRows)
private def box17459_1_gram1_run0 : Option (Grid 12) := box17459_1_gram1_run0Rows.map Grid.ofRows
private theorem box17459_1_gram1_run0_eq : (box17459_1_gram0_left.bind (run row17459Orientation.signs 32 0x90b6b096b6726052b281b690659081302130321082b7b2879083805387b250626052b091b28165902150513021303210b287905387b2506265902150513021303210b2878095905387625062659076502150513021303210905350626590905350626590)) = box17459_1_gram1_run0 := by decide +kernel

private def box17459_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_1_gram1_run0.bind (run row17459Orientation.signs 18 0x90b6b096b6726052b281b690659081302130321082b7b2879083805387b250626052b091))).map Grid.toRows)
private def box17459_1_gram1_run32 : Option (Grid 12) := box17459_1_gram1_run32Rows.map Grid.ofRows
private theorem box17459_1_gram1_run32_eq : (box17459_1_gram1_run0.bind (run row17459Orientation.signs 18 0x90b6b096b6726052b281b690659081302130321082b7b2879083805387b250626052b091)) = box17459_1_gram1_run32 := by decide +kernel

private theorem box17459_1_gram1_run : box17459_1_gram0_left.bind (run row17459Orientation.signs 50 0x90b6b096b6726052b281b690659081302130321082b7b2879083805387b250626052b091b28165902150513021303210b287905387b2506265902150513021303210b2878095905387625062659076502150513021303210905350626590905350626590) = box17459_1_gram1_run32 :=
  run_from_eq row17459Orientation.signs 32 18 0x90b6b096b6726052b281b690659081302130321082b7b2879083805387b250626052b091b28165902150513021303210b287905387b2506265902150513021303210b2878095905387625062659076502150513021303210905350626590905350626590 box17459_1_gram1_run0_eq (box17459_1_gram1_run32_eq)

def box17459_1_gram1 : Tree 12 := .close 50 0x90b6b096b6726052b281b690659081302130321082b7b2879083805387b250626052b091b28165902150513021303210b287905387b2506265902150513021303210b2878095905387625062659076502150513021303210905350626590905350626590
private theorem box17459_1_gram1_checked : box17459_1_gram1.checkToFrom row17459Orientation.signs (fun _ => false) box17459_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box17459_1_gram1_run (by decide +kernel)

private def box17459_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_1_gram0_right.bind (run row17459Orientation.signs 32 0xb762b281b690218082b7b28780b6b096b086b09476a2b6728762b2814031b287a2869485a8b481938453914387b276a291804310b287a296a9b4ba428091b28192814031b6904310948581938453914340318490918021804310b09480534053))).map Grid.toRows)
private def box17459_1_gram2_run0 : Option (Grid 12) := box17459_1_gram2_run0Rows.map Grid.ofRows
private theorem box17459_1_gram2_run0_eq : (box17459_1_gram0_right.bind (run row17459Orientation.signs 32 0xb762b281b690218082b7b28780b6b096b086b09476a2b6728762b2814031b287a2869485a8b481938453914387b276a291804310b287a296a9b4ba428091b28192814031b6904310948581938453914340318490918021804310b09480534053)) = box17459_1_gram2_run0 := by decide +kernel

private def box17459_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_1_gram2_run0.bind (run row17459Orientation.signs 16 0xb762b281b690218082b7b28780b6b096b086b09476a2b6728762b2814031b287))).map Grid.toRows)
private def box17459_1_gram2_run32 : Option (Grid 12) := box17459_1_gram2_run32Rows.map Grid.ofRows
private theorem box17459_1_gram2_run32_eq : (box17459_1_gram2_run0.bind (run row17459Orientation.signs 16 0xb762b281b690218082b7b28780b6b096b086b09476a2b6728762b2814031b287)) = box17459_1_gram2_run32 := by decide +kernel

private theorem box17459_1_gram2_run : box17459_1_gram0_right.bind (run row17459Orientation.signs 48 0xb762b281b690218082b7b28780b6b096b086b09476a2b6728762b2814031b287a2869485a8b481938453914387b276a291804310b287a296a9b4ba428091b28192814031b6904310948581938453914340318490918021804310b09480534053) = box17459_1_gram2_run32 :=
  run_from_eq row17459Orientation.signs 32 16 0xb762b281b690218082b7b28780b6b096b086b09476a2b6728762b2814031b287a2869485a8b481938453914387b276a291804310b287a296a9b4ba428091b28192814031b6904310948581938453914340318490918021804310b09480534053 box17459_1_gram2_run0_eq (box17459_1_gram2_run32_eq)

def box17459_1_gram2 : Tree 12 := .close 48 0xb762b281b690218082b7b28780b6b096b086b09476a2b6728762b2814031b287a2869485a8b481938453914387b276a291804310b287a296a9b4ba428091b28192814031b6904310948581938453914340318490918021804310b09480534053
private theorem box17459_1_gram2_checked : box17459_1_gram2.checkToFrom row17459Orientation.signs (fun _ => false) box17459_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box17459_1_gram2_run (by decide +kernel)

def box17459_1_gram0 : Tree 12 := .split 7 0x213040314391b69842539143b082 0 5 (106555624480375) box17459_1_gram1 box17459_1_gram2
private theorem box17459_1_gram0_checked : box17459_1_gram0.checkToFrom row17459Orientation.signs (fun _ => false) box17459_1_start = true :=
  Tree.checkToFrom_split_eq box17459_1_gram0_run box17459_1_gram0_left_eq box17459_1_gram0_right_eq box17459_1_gram1_checked box17459_1_gram2_checked

def box17459_1 : CoherenceTree 12 := .box box17459_1_gram0

theorem box17459_1_checked : box17459_1.withAngles row17459Pattern row17459Orientation.signs row17459Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17459Pattern) (s := row17459Orientation.signs) (cuts := row17459Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box17459_1_gram0)
    box17459_1_start_eq box17459_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
