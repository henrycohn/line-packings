module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26719 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26719_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26719Pattern row26719Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box26719_4_start : Option (Grid 12) := box26719_4_startRows.map Grid.ofRows
private theorem box26719_4_start_eq : (some (angleStart row26719Pattern row26719Cuts (206373934487043, 206743370393976))) = box26719_4_start := by decide +kernel

private def box26719_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_4_start.bind (run row26719Orientation.signs 16 0x9184b08392538230321098b4b3842150b49898b4904380437081804185315021))).map Grid.toRows)
private def box26719_4_gram0_run0 : Option (Grid 12) := box26719_4_gram0_run0Rows.map Grid.ofRows
private theorem box26719_4_gram0_run0_eq : (box26719_4_start.bind (run row26719Orientation.signs 16 0x9184b08392538230321098b4b3842150b49898b4904380437081804185315021)) = box26719_4_gram0_run0 := by decide +kernel

private theorem box26719_4_gram0_run : box26719_4_start.bind (run row26719Orientation.signs 16 0x9184b08392538230321098b4b3842150b49898b4904380437081804185315021) = box26719_4_gram0_run0 :=
  box26719_4_gram0_run0_eq

private def box26719_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_4_gram0_run0 0 0 4 7 (-99362826577741) false).map Grid.toRows)
private def box26719_4_gram0_left : Option (Grid 12) := box26719_4_gram0_leftRows.map Grid.ofRows
private theorem box26719_4_gram0_left_eq : splitChild? row26719Orientation.signs box26719_4_gram0_run0 0 0 4 7 (-99362826577741) false = box26719_4_gram0_left := by decide +kernel

private def box26719_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_4_gram0_run0 0 0 4 7 (-99362826577741) true).map Grid.toRows)
private def box26719_4_gram0_right : Option (Grid 12) := box26719_4_gram0_rightRows.map Grid.ofRows
private theorem box26719_4_gram0_right_eq : splitChild? row26719Orientation.signs box26719_4_gram0_run0 0 0 4 7 (-99362826577741) true = box26719_4_gram0_right := by decide +kernel

private def box26719_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_4_gram0_left.bind (run row26719Orientation.signs 25 0x9843938298729842874292818231423121808240823032104297324142317480218082749174708142977194748071808740))).map Grid.toRows)
private def box26719_4_gram1_run0 : Option (Grid 12) := box26719_4_gram1_run0Rows.map Grid.ofRows
private theorem box26719_4_gram1_run0_eq : (box26719_4_gram0_left.bind (run row26719Orientation.signs 25 0x9843938298729842874292818231423121808240823032104297324142317480218082749174708142977194748071808740)) = box26719_4_gram1_run0 := by decide +kernel

private theorem box26719_4_gram1_run : box26719_4_gram0_left.bind (run row26719Orientation.signs 25 0x9843938298729842874292818231423121808240823032104297324142317480218082749174708142977194748071808740) = box26719_4_gram1_run0 :=
  box26719_4_gram1_run0_eq

def box26719_4_gram1 : Tree 12 := .close 25 0x9843938298729842874292818231423121808240823032104297324142317480218082749174708142977194748071808740
private theorem box26719_4_gram1_checked : box26719_4_gram1.checkToFrom row26719Orientation.signs (fun _ => false) box26719_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box26719_4_gram1_run (by decide +kernel)

private theorem box26719_4_gram2_run : box26719_4_gram0_right.bind (run row26719Orientation.signs 0 0x0) = box26719_4_gram0_right :=
  run_from_zero row26719Orientation.signs 0 box26719_4_gram0_right

private def box26719_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_4_gram0_right 0 0 0 7 (96314112208807) false).map Grid.toRows)
private def box26719_4_gram2_left : Option (Grid 12) := box26719_4_gram2_leftRows.map Grid.ofRows
private theorem box26719_4_gram2_left_eq : splitChild? row26719Orientation.signs box26719_4_gram0_right 0 0 0 7 (96314112208807) false = box26719_4_gram2_left := by decide +kernel

private def box26719_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_4_gram0_right 0 0 0 7 (96314112208807) true).map Grid.toRows)
private def box26719_4_gram2_right : Option (Grid 12) := box26719_4_gram2_rightRows.map Grid.ofRows
private theorem box26719_4_gram2_right_eq : splitChild? row26719Orientation.signs box26719_4_gram0_right 0 0 0 7 (96314112208807) true = box26719_4_gram2_right := by decide +kernel

private def box26719_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_4_gram2_left.bind (run row26719Orientation.signs 32 0x87b1872171808750825087407054b183b143b352b152b53254815381328150815480321085b7b287b175b384b184823187218521b580b4807180218082307120321085b7b593b08250818231852153215021328021808230321082b7218082708740))).map Grid.toRows)
private def box26719_4_gram3_run0 : Option (Grid 12) := box26719_4_gram3_run0Rows.map Grid.ofRows
private theorem box26719_4_gram3_run0_eq : (box26719_4_gram2_left.bind (run row26719Orientation.signs 32 0x87b1872171808750825087407054b183b143b352b152b53254815381328150815480321085b7b287b175b384b184823187218521b580b4807180218082307120321085b7b593b08250818231852153215021328021808230321082b7218082708740)) = box26719_4_gram3_run0 := by decide +kernel

private def box26719_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_4_gram3_run0.bind (run row26719Orientation.signs 17 0x87b1872171808750825087407054b183b143b352b152b53254815381328150815480))).map Grid.toRows)
private def box26719_4_gram3_run32 : Option (Grid 12) := box26719_4_gram3_run32Rows.map Grid.ofRows
private theorem box26719_4_gram3_run32_eq : (box26719_4_gram3_run0.bind (run row26719Orientation.signs 17 0x87b1872171808750825087407054b183b143b352b152b53254815381328150815480)) = box26719_4_gram3_run32 := by decide +kernel

private theorem box26719_4_gram3_run : box26719_4_gram2_left.bind (run row26719Orientation.signs 49 0x87b1872171808750825087407054b183b143b352b152b53254815381328150815480321085b7b287b175b384b184823187218521b580b4807180218082307120321085b7b593b08250818231852153215021328021808230321082b7218082708740) = box26719_4_gram3_run32 :=
  run_from_eq row26719Orientation.signs 32 17 0x87b1872171808750825087407054b183b143b352b152b53254815381328150815480321085b7b287b175b384b184823187218521b580b4807180218082307120321085b7b593b08250818231852153215021328021808230321082b7218082708740 box26719_4_gram3_run0_eq (box26719_4_gram3_run32_eq)

def box26719_4_gram3 : Tree 12 := .close 49 0x87b1872171808750825087407054b183b143b352b152b53254815381328150815480321085b7b287b175b384b184823187218521b580b4807180218082307120321085b7b593b08250818231852153215021328021808230321082b7218082708740
private theorem box26719_4_gram3_checked : box26719_4_gram3.checkToFrom row26719Orientation.signs (fun _ => false) box26719_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box26719_4_gram3_run (by decide +kernel)

private def box26719_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_4_gram2_right.bind (run row26719Orientation.signs 4 0xb9809840b0729072))).map Grid.toRows)
private def box26719_4_gram4_run0 : Option (Grid 12) := box26719_4_gram4_run0Rows.map Grid.ofRows
private theorem box26719_4_gram4_run0_eq : (box26719_4_gram2_right.bind (run row26719Orientation.signs 4 0xb9809840b0729072)) = box26719_4_gram4_run0 := by decide +kernel

private theorem box26719_4_gram4_run : box26719_4_gram2_right.bind (run row26719Orientation.signs 4 0xb9809840b0729072) = box26719_4_gram4_run0 :=
  box26719_4_gram4_run0_eq

def box26719_4_gram4 : Tree 12 := .close 4 0xb9809840b0729072
private theorem box26719_4_gram4_checked : box26719_4_gram4.checkToFrom row26719Orientation.signs (fun _ => false) box26719_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box26719_4_gram4_run (by decide +kernel)

def box26719_4_gram2 : Tree 12 := .split 0 0x0 0 7 (96314112208807) box26719_4_gram3 box26719_4_gram4
private theorem box26719_4_gram2_checked : box26719_4_gram2.checkToFrom row26719Orientation.signs (fun _ => false) box26719_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box26719_4_gram2_run box26719_4_gram2_left_eq box26719_4_gram2_right_eq box26719_4_gram3_checked box26719_4_gram4_checked

def box26719_4_gram0 : Tree 12 := .split 16 0x9184b08392538230321098b4b3842150b49898b4904380437081804185315021 4 7 (-99362826577741) box26719_4_gram1 box26719_4_gram2
private theorem box26719_4_gram0_checked : box26719_4_gram0.checkToFrom row26719Orientation.signs (fun _ => false) box26719_4_start = true :=
  Tree.checkToFrom_split_eq box26719_4_gram0_run box26719_4_gram0_left_eq box26719_4_gram0_right_eq box26719_4_gram1_checked box26719_4_gram2_checked

def box26719_4 : CoherenceTree 12 := .box box26719_4_gram0

theorem box26719_4_checked : box26719_4.withAngles row26719Pattern row26719Orientation.signs row26719Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26719Pattern) (s := row26719Orientation.signs) (cuts := row26719Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box26719_4_gram0)
    box26719_4_start_eq box26719_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
