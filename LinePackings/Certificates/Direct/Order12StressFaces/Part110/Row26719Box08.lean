module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26719 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26719_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26719Pattern row26719Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box26719_8_start : Option (Grid 12) := box26719_8_startRows.map Grid.ofRows
private theorem box26719_8_start_eq : (some (angleStart row26719Pattern row26719Cuts (207851678114774, 208221114021707))) = box26719_8_start := by decide +kernel

private def box26719_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_8_start.bind (run row26719Orientation.signs 19 0x9184b08392538230321042b898b4b38421508230b49898b49043804370818041502121303210))).map Grid.toRows)
private def box26719_8_gram0_run0 : Option (Grid 12) := box26719_8_gram0_run0Rows.map Grid.ofRows
private theorem box26719_8_gram0_run0_eq : (box26719_8_start.bind (run row26719Orientation.signs 19 0x9184b08392538230321042b898b4b38421508230b49898b49043804370818041502121303210)) = box26719_8_gram0_run0 := by decide +kernel

private theorem box26719_8_gram0_run : box26719_8_start.bind (run row26719Orientation.signs 19 0x9184b08392538230321042b898b4b38421508230b49898b49043804370818041502121303210) = box26719_8_gram0_run0 :=
  box26719_8_gram0_run0_eq

private def box26719_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_8_gram0_run0 0 0 4 7 (-98883333091501) false).map Grid.toRows)
private def box26719_8_gram0_left : Option (Grid 12) := box26719_8_gram0_leftRows.map Grid.ofRows
private theorem box26719_8_gram0_left_eq : splitChild? row26719Orientation.signs box26719_8_gram0_run0 0 0 4 7 (-98883333091501) false = box26719_8_gram0_left := by decide +kernel

private def box26719_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_8_gram0_run0 0 0 4 7 (-98883333091501) true).map Grid.toRows)
private def box26719_8_gram0_right : Option (Grid 12) := box26719_8_gram0_rightRows.map Grid.ofRows
private theorem box26719_8_gram0_right_eq : splitChild? row26719Orientation.signs box26719_8_gram0_run0 0 0 4 7 (-98883333091501) true = box26719_8_gram0_right := by decide +kernel

private def box26719_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_8_gram0_left.bind (run row26719Orientation.signs 27 0x843282314231218082403240321042979281824132414231214082303210429791744231748071802180874082747081429771947480))).map Grid.toRows)
private def box26719_8_gram1_run0 : Option (Grid 12) := box26719_8_gram1_run0Rows.map Grid.ofRows
private theorem box26719_8_gram1_run0_eq : (box26719_8_gram0_left.bind (run row26719Orientation.signs 27 0x843282314231218082403240321042979281824132414231214082303210429791744231748071802180874082747081429771947480)) = box26719_8_gram1_run0 := by decide +kernel

private theorem box26719_8_gram1_run : box26719_8_gram0_left.bind (run row26719Orientation.signs 27 0x843282314231218082403240321042979281824132414231214082303210429791744231748071802180874082747081429771947480) = box26719_8_gram1_run0 :=
  box26719_8_gram1_run0_eq

def box26719_8_gram1 : Tree 12 := .close 27 0x843282314231218082403240321042979281824132414231214082303210429791744231748071802180874082747081429771947480
private theorem box26719_8_gram1_checked : box26719_8_gram1.checkToFrom row26719Orientation.signs (fun _ => false) box26719_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box26719_8_gram1_run (by decide +kernel)

private theorem box26719_8_gram2_run : box26719_8_gram0_right.bind (run row26719Orientation.signs 0 0x0) = box26719_8_gram0_right :=
  run_from_zero row26719Orientation.signs 0 box26719_8_gram0_right

private def box26719_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_8_gram0_right 0 0 0 7 (95549247217675) false).map Grid.toRows)
private def box26719_8_gram2_left : Option (Grid 12) := box26719_8_gram2_leftRows.map Grid.ofRows
private theorem box26719_8_gram2_left_eq : splitChild? row26719Orientation.signs box26719_8_gram0_right 0 0 0 7 (95549247217675) false = box26719_8_gram2_left := by decide +kernel

private def box26719_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_8_gram0_right 0 0 0 7 (95549247217675) true).map Grid.toRows)
private def box26719_8_gram2_right : Option (Grid 12) := box26719_8_gram2_rightRows.map Grid.ofRows
private theorem box26719_8_gram2_right_eq : splitChild? row26719Orientation.signs box26719_8_gram0_right 0 0 0 7 (95549247217675) true = box26719_8_gram2_right := by decide +kernel

private def box26719_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_8_gram2_left.bind (run row26719Orientation.signs 32 0x907270b890b4b081b480b180b043b152b58085b7b287b175b384b043b08250818231b5218521b480b180718021808720321085b7b175b384b0839253b532b1328231b4807180218087203210b287b384b184b083b382b0828231b480218082303210b384b0825321b4803280218082303210b082218082708740))).map Grid.toRows)
private def box26719_8_gram3_run0 : Option (Grid 12) := box26719_8_gram3_run0Rows.map Grid.ofRows
private theorem box26719_8_gram3_run0_eq : (box26719_8_gram2_left.bind (run row26719Orientation.signs 32 0x907270b890b4b081b480b180b043b152b58085b7b287b175b384b043b08250818231b5218521b480b180718021808720321085b7b175b384b0839253b532b1328231b4807180218087203210b287b384b184b083b382b0828231b480218082303210b384b0825321b4803280218082303210b082218082708740)) = box26719_8_gram3_run0 := by decide +kernel

private def box26719_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_8_gram3_run0.bind (run row26719Orientation.signs 29 0x907270b890b4b081b480b180b043b152b58085b7b287b175b384b043b08250818231b5218521b480b180718021808720321085b7b175b384b083))).map Grid.toRows)
private def box26719_8_gram3_run32 : Option (Grid 12) := box26719_8_gram3_run32Rows.map Grid.ofRows
private theorem box26719_8_gram3_run32_eq : (box26719_8_gram3_run0.bind (run row26719Orientation.signs 29 0x907270b890b4b081b480b180b043b152b58085b7b287b175b384b043b08250818231b5218521b480b180718021808720321085b7b175b384b083)) = box26719_8_gram3_run32 := by decide +kernel

private theorem box26719_8_gram3_run : box26719_8_gram2_left.bind (run row26719Orientation.signs 61 0x907270b890b4b081b480b180b043b152b58085b7b287b175b384b043b08250818231b5218521b480b180718021808720321085b7b175b384b0839253b532b1328231b4807180218087203210b287b384b184b083b382b0828231b480218082303210b384b0825321b4803280218082303210b082218082708740) = box26719_8_gram3_run32 :=
  run_from_eq row26719Orientation.signs 32 29 0x907270b890b4b081b480b180b043b152b58085b7b287b175b384b043b08250818231b5218521b480b180718021808720321085b7b175b384b0839253b532b1328231b4807180218087203210b287b384b184b083b382b0828231b480218082303210b384b0825321b4803280218082303210b082218082708740 box26719_8_gram3_run0_eq (box26719_8_gram3_run32_eq)

def box26719_8_gram3 : Tree 12 := .close 61 0x907270b890b4b081b480b180b043b152b58085b7b287b175b384b043b08250818231b5218521b480b180718021808720321085b7b175b384b0839253b532b1328231b4807180218087203210b287b384b184b083b382b0828231b480218082303210b384b0825321b4803280218082303210b082218082708740
private theorem box26719_8_gram3_checked : box26719_8_gram3.checkToFrom row26719Orientation.signs (fun _ => false) box26719_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box26719_8_gram3_run (by decide +kernel)

private def box26719_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_8_gram2_right.bind (run row26719Orientation.signs 6 0xb094b084b490b480b0729072))).map Grid.toRows)
private def box26719_8_gram4_run0 : Option (Grid 12) := box26719_8_gram4_run0Rows.map Grid.ofRows
private theorem box26719_8_gram4_run0_eq : (box26719_8_gram2_right.bind (run row26719Orientation.signs 6 0xb094b084b490b480b0729072)) = box26719_8_gram4_run0 := by decide +kernel

private theorem box26719_8_gram4_run : box26719_8_gram2_right.bind (run row26719Orientation.signs 6 0xb094b084b490b480b0729072) = box26719_8_gram4_run0 :=
  box26719_8_gram4_run0_eq

def box26719_8_gram4 : Tree 12 := .close 6 0xb094b084b490b480b0729072
private theorem box26719_8_gram4_checked : box26719_8_gram4.checkToFrom row26719Orientation.signs (fun _ => false) box26719_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box26719_8_gram4_run (by decide +kernel)

def box26719_8_gram2 : Tree 12 := .split 0 0x0 0 7 (95549247217675) box26719_8_gram3 box26719_8_gram4
private theorem box26719_8_gram2_checked : box26719_8_gram2.checkToFrom row26719Orientation.signs (fun _ => false) box26719_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box26719_8_gram2_run box26719_8_gram2_left_eq box26719_8_gram2_right_eq box26719_8_gram3_checked box26719_8_gram4_checked

def box26719_8_gram0 : Tree 12 := .split 19 0x9184b08392538230321042b898b4b38421508230b49898b49043804370818041502121303210 4 7 (-98883333091501) box26719_8_gram1 box26719_8_gram2
private theorem box26719_8_gram0_checked : box26719_8_gram0.checkToFrom row26719Orientation.signs (fun _ => false) box26719_8_start = true :=
  Tree.checkToFrom_split_eq box26719_8_gram0_run box26719_8_gram0_left_eq box26719_8_gram0_right_eq box26719_8_gram1_checked box26719_8_gram2_checked

def box26719_8 : CoherenceTree 12 := .box box26719_8_gram0

theorem box26719_8_checked : box26719_8.withAngles row26719Pattern row26719Orientation.signs row26719Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26719Pattern) (s := row26719Orientation.signs) (cuts := row26719Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box26719_8_gram0)
    box26719_8_start_eq box26719_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
