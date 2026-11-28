module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17459 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17459_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17459Pattern row17459Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box17459_4_start : Option (Grid 12) := box17459_4_startRows.map Grid.ofRows
private theorem box17459_4_start_eq : (some (angleStart row17459Pattern row17459Cuts (206743370393976, 207482242207841))) = box17459_4_start := by decide +kernel

private def box17459_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_4_start.bind (run row17459Orientation.signs 16 0x50b9b09197a5a9b4ba424031213043b9b698328661944253b5439143b382b082))).map Grid.toRows)
private def box17459_4_gram0_run0 : Option (Grid 12) := box17459_4_gram0_run0Rows.map Grid.ofRows
private theorem box17459_4_gram0_run0_eq : (box17459_4_start.bind (run row17459Orientation.signs 16 0x50b9b09197a5a9b4ba424031213043b9b698328661944253b5439143b382b082)) = box17459_4_gram0_run0 := by decide +kernel

private theorem box17459_4_gram0_run : box17459_4_start.bind (run row17459Orientation.signs 16 0x50b9b09197a5a9b4ba424031213043b9b698328661944253b5439143b382b082) = box17459_4_gram0_run0 :=
  box17459_4_gram0_run0_eq

private def box17459_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_4_gram0_run0 0 0 0 5 (105829311484309) false).map Grid.toRows)
private def box17459_4_gram0_left : Option (Grid 12) := box17459_4_gram0_leftRows.map Grid.ofRows
private theorem box17459_4_gram0_left_eq : splitChild? row17459Orientation.signs box17459_4_gram0_run0 0 0 0 5 (105829311484309) false = box17459_4_gram0_left := by decide +kernel

private def box17459_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_4_gram0_run0 0 0 0 5 (105829311484309) true).map Grid.toRows)
private def box17459_4_gram0_right : Option (Grid 12) := box17459_4_gram0_rightRows.map Grid.ofRows
private theorem box17459_4_gram0_right_eq : splitChild? row17459Orientation.signs box17459_4_gram0_run0 0 0 0 5 (105829311484309) true = box17459_4_gram0_right := by decide +kernel

private theorem box17459_4_gram1_run : box17459_4_gram0_left.bind (run row17459Orientation.signs 0 0x0) = box17459_4_gram0_left :=
  run_from_zero row17459Orientation.signs 0 box17459_4_gram0_left

private def box17459_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_4_gram0_left 0 0 0 5 (66191775541115) false).map Grid.toRows)
private def box17459_4_gram1_left : Option (Grid 12) := box17459_4_gram1_leftRows.map Grid.ofRows
private theorem box17459_4_gram1_left_eq : splitChild? row17459Orientation.signs box17459_4_gram0_left 0 0 0 5 (66191775541115) false = box17459_4_gram1_left := by decide +kernel

private def box17459_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_4_gram0_left 0 0 0 5 (66191775541115) true).map Grid.toRows)
private def box17459_4_gram1_right : Option (Grid 12) := box17459_4_gram1_rightRows.map Grid.ofRows
private theorem box17459_4_gram1_right_eq : splitChild? row17459Orientation.signs box17459_4_gram0_left 0 0 0 5 (66191775541115) true = box17459_4_gram1_right := by decide +kernel

private def box17459_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_4_gram1_left.bind (run row17459Orientation.signs 5 0x90659053506265906520))).map Grid.toRows)
private def box17459_4_gram2_run0 : Option (Grid 12) := box17459_4_gram2_run0Rows.map Grid.ofRows
private theorem box17459_4_gram2_run0_eq : (box17459_4_gram1_left.bind (run row17459Orientation.signs 5 0x90659053506265906520)) = box17459_4_gram2_run0 := by decide +kernel

private theorem box17459_4_gram2_run : box17459_4_gram1_left.bind (run row17459Orientation.signs 5 0x90659053506265906520) = box17459_4_gram2_run0 :=
  box17459_4_gram2_run0_eq

def box17459_4_gram2 : Tree 12 := .close 5 0x90659053506265906520
private theorem box17459_4_gram2_checked : box17459_4_gram2.checkToFrom row17459Orientation.signs (fun _ => false) box17459_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box17459_4_gram2_run (by decide +kernel)

private def box17459_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_4_gram1_right.bind (run row17459Orientation.signs 32 0x8032324180318160216060b961b8b6a7ba74b69086907650652074b98295706574539253976260524391b08165909180618076508130652073659265b09490839253805373826352605265903210809591539053215051306520))).map Grid.toRows)
private def box17459_4_gram3_run0 : Option (Grid 12) := box17459_4_gram3_run0Rows.map Grid.ofRows
private theorem box17459_4_gram3_run0_eq : (box17459_4_gram1_right.bind (run row17459Orientation.signs 32 0x8032324180318160216060b961b8b6a7ba74b69086907650652074b98295706574539253976260524391b08165909180618076508130652073659265b09490839253805373826352605265903210809591539053215051306520)) = box17459_4_gram3_run0 := by decide +kernel

private def box17459_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_4_gram3_run0.bind (run row17459Orientation.signs 13 0x8032324180318160216060b961b8b6a7ba74b690869076506520))).map Grid.toRows)
private def box17459_4_gram3_run32 : Option (Grid 12) := box17459_4_gram3_run32Rows.map Grid.ofRows
private theorem box17459_4_gram3_run32_eq : (box17459_4_gram3_run0.bind (run row17459Orientation.signs 13 0x8032324180318160216060b961b8b6a7ba74b690869076506520)) = box17459_4_gram3_run32 := by decide +kernel

private theorem box17459_4_gram3_run : box17459_4_gram1_right.bind (run row17459Orientation.signs 45 0x8032324180318160216060b961b8b6a7ba74b69086907650652074b98295706574539253976260524391b08165909180618076508130652073659265b09490839253805373826352605265903210809591539053215051306520) = box17459_4_gram3_run32 :=
  run_from_eq row17459Orientation.signs 32 13 0x8032324180318160216060b961b8b6a7ba74b69086907650652074b98295706574539253976260524391b08165909180618076508130652073659265b09490839253805373826352605265903210809591539053215051306520 box17459_4_gram3_run0_eq (box17459_4_gram3_run32_eq)

def box17459_4_gram3 : Tree 12 := .close 45 0x8032324180318160216060b961b8b6a7ba74b69086907650652074b98295706574539253976260524391b08165909180618076508130652073659265b09490839253805373826352605265903210809591539053215051306520
private theorem box17459_4_gram3_checked : box17459_4_gram3.checkToFrom row17459Orientation.signs (fun _ => false) box17459_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box17459_4_gram3_run (by decide +kernel)

def box17459_4_gram1 : Tree 12 := .split 0 0x0 0 5 (66191775541115) box17459_4_gram2 box17459_4_gram3
private theorem box17459_4_gram1_checked : box17459_4_gram1.checkToFrom row17459Orientation.signs (fun _ => false) box17459_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17459_4_gram1_run box17459_4_gram1_left_eq box17459_4_gram1_right_eq box17459_4_gram2_checked box17459_4_gram3_checked

private def box17459_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_4_gram0_right.bind (run row17459Orientation.signs 32 0x82b787a6a8b4845376a2ba42b2812180a8604310a2868295a8b4a094819384539253914380919281a0414031918032404310a296a875a194914380919281403184909180218042504310509880534053914340314350))).map Grid.toRows)
private def box17459_4_gram4_run0 : Option (Grid 12) := box17459_4_gram4_run0Rows.map Grid.ofRows
private theorem box17459_4_gram4_run0_eq : (box17459_4_gram0_right.bind (run row17459Orientation.signs 32 0x82b787a6a8b4845376a2ba42b2812180a8604310a2868295a8b4a094819384539253914380919281a0414031918032404310a296a875a194914380919281403184909180218042504310509880534053914340314350)) = box17459_4_gram4_run0 := by decide +kernel

private def box17459_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_4_gram4_run0.bind (run row17459Orientation.signs 11 0x82b787a6a8b4845376a2ba42b2812180a8604310a286))).map Grid.toRows)
private def box17459_4_gram4_run32 : Option (Grid 12) := box17459_4_gram4_run32Rows.map Grid.ofRows
private theorem box17459_4_gram4_run32_eq : (box17459_4_gram4_run0.bind (run row17459Orientation.signs 11 0x82b787a6a8b4845376a2ba42b2812180a8604310a286)) = box17459_4_gram4_run32 := by decide +kernel

private theorem box17459_4_gram4_run : box17459_4_gram0_right.bind (run row17459Orientation.signs 43 0x82b787a6a8b4845376a2ba42b2812180a8604310a2868295a8b4a094819384539253914380919281a0414031918032404310a296a875a194914380919281403184909180218042504310509880534053914340314350) = box17459_4_gram4_run32 :=
  run_from_eq row17459Orientation.signs 32 11 0x82b787a6a8b4845376a2ba42b2812180a8604310a2868295a8b4a094819384539253914380919281a0414031918032404310a296a875a194914380919281403184909180218042504310509880534053914340314350 box17459_4_gram4_run0_eq (box17459_4_gram4_run32_eq)

def box17459_4_gram4 : Tree 12 := .close 43 0x82b787a6a8b4845376a2ba42b2812180a8604310a2868295a8b4a094819384539253914380919281a0414031918032404310a296a875a194914380919281403184909180218042504310509880534053914340314350
private theorem box17459_4_gram4_checked : box17459_4_gram4.checkToFrom row17459Orientation.signs (fun _ => false) box17459_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box17459_4_gram4_run (by decide +kernel)

def box17459_4_gram0 : Tree 12 := .split 16 0x50b9b09197a5a9b4ba424031213043b9b698328661944253b5439143b382b082 0 5 (105829311484309) box17459_4_gram1 box17459_4_gram4
private theorem box17459_4_gram0_checked : box17459_4_gram0.checkToFrom row17459Orientation.signs (fun _ => false) box17459_4_start = true :=
  Tree.checkToFrom_split_eq box17459_4_gram0_run box17459_4_gram0_left_eq box17459_4_gram0_right_eq box17459_4_gram1_checked box17459_4_gram4_checked

def box17459_4 : CoherenceTree 12 := .box box17459_4_gram0

theorem box17459_4_checked : box17459_4.withAngles row17459Pattern row17459Orientation.signs row17459Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17459Pattern) (s := row17459Orientation.signs) (cuts := row17459Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box17459_4_gram0)
    box17459_4_start_eq box17459_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
