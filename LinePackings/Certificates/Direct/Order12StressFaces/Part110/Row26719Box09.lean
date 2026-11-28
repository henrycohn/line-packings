module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26719 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26719_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26719Pattern row26719Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box26719_9_start : Option (Grid 12) := box26719_9_startRows.map Grid.ofRows
private theorem box26719_9_start_eq : (some (angleStart row26719Pattern row26719Cuts (208221114021707, 208590549928640))) = box26719_9_start := by decide +kernel

private def box26719_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_9_start.bind (run row26719Orientation.signs 18 0xb08342b8b3849184925382303210b49898b42150b4989043804370818041853150212150))).map Grid.toRows)
private def box26719_9_gram0_run0 : Option (Grid 12) := box26719_9_gram0_run0Rows.map Grid.ofRows
private theorem box26719_9_gram0_run0_eq : (box26719_9_start.bind (run row26719Orientation.signs 18 0xb08342b8b3849184925382303210b49898b42150b4989043804370818041853150212150)) = box26719_9_gram0_run0 := by decide +kernel

private theorem box26719_9_gram0_run : box26719_9_start.bind (run row26719Orientation.signs 18 0xb08342b8b3849184925382303210b49898b42150b4989043804370818041853150212150) = box26719_9_gram0_run0 :=
  box26719_9_gram0_run0_eq

private def box26719_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_9_gram0_run0 0 0 4 7 (-98736912185642) false).map Grid.toRows)
private def box26719_9_gram0_left : Option (Grid 12) := box26719_9_gram0_leftRows.map Grid.ofRows
private theorem box26719_9_gram0_left_eq : splitChild? row26719Orientation.signs box26719_9_gram0_run0 0 0 4 7 (-98736912185642) false = box26719_9_gram0_left := by decide +kernel

private def box26719_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_9_gram0_run0 0 0 4 7 (-98736912185642) true).map Grid.toRows)
private def box26719_9_gram0_right : Option (Grid 12) := box26719_9_gram0_rightRows.map Grid.ofRows
private theorem box26719_9_gram0_right_eq : splitChild? row26719Orientation.signs box26719_9_gram0_run0 0 0 4 7 (-98736912185642) true = box26719_9_gram0_right := by decide +kernel

private def box26719_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_9_gram0_left.bind (run row26719Orientation.signs 32 0x905454935093957390439382738290829872984287429542928182314231542153215021738042802180824082303210429798b49281824132414231b4802140823032104297918482749174b074b083925332414231748071802180874098b4b38482747081b48042977194b0747480))).map Grid.toRows)
private def box26719_9_gram1_run0 : Option (Grid 12) := box26719_9_gram1_run0Rows.map Grid.ofRows
private theorem box26719_9_gram1_run0_eq : (box26719_9_gram0_left.bind (run row26719Orientation.signs 32 0x905454935093957390439382738290829872984287429542928182314231542153215021738042802180824082303210429798b49281824132414231b4802140823032104297918482749174b074b083925332414231748071802180874098b4b38482747081b48042977194b0747480)) = box26719_9_gram1_run0 := by decide +kernel

private def box26719_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_9_gram1_run0.bind (run row26719Orientation.signs 24 0x905454935093957390439382738290829872984287429542928182314231542153215021738042802180824082303210))).map Grid.toRows)
private def box26719_9_gram1_run32 : Option (Grid 12) := box26719_9_gram1_run32Rows.map Grid.ofRows
private theorem box26719_9_gram1_run32_eq : (box26719_9_gram1_run0.bind (run row26719Orientation.signs 24 0x905454935093957390439382738290829872984287429542928182314231542153215021738042802180824082303210)) = box26719_9_gram1_run32 := by decide +kernel

private theorem box26719_9_gram1_run : box26719_9_gram0_left.bind (run row26719Orientation.signs 56 0x905454935093957390439382738290829872984287429542928182314231542153215021738042802180824082303210429798b49281824132414231b4802140823032104297918482749174b074b083925332414231748071802180874098b4b38482747081b48042977194b0747480) = box26719_9_gram1_run32 :=
  run_from_eq row26719Orientation.signs 32 24 0x905454935093957390439382738290829872984287429542928182314231542153215021738042802180824082303210429798b49281824132414231b4802140823032104297918482749174b074b083925332414231748071802180874098b4b38482747081b48042977194b0747480 box26719_9_gram1_run0_eq (box26719_9_gram1_run32_eq)

def box26719_9_gram1 : Tree 12 := .close 56 0x905454935093957390439382738290829872984287429542928182314231542153215021738042802180824082303210429798b49281824132414231b4802140823032104297918482749174b074b083925332414231748071802180874098b4b38482747081b48042977194b0747480
private theorem box26719_9_gram1_checked : box26719_9_gram1.checkToFrom row26719Orientation.signs (fun _ => false) box26719_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box26719_9_gram1_run (by decide +kernel)

private theorem box26719_9_gram2_run : box26719_9_gram0_right.bind (run row26719Orientation.signs 0 0x0) = box26719_9_gram0_right :=
  run_from_zero row26719Orientation.signs 0 box26719_9_gram0_right

private def box26719_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_9_gram0_right 0 0 0 7 (95342811403323) false).map Grid.toRows)
private def box26719_9_gram2_left : Option (Grid 12) := box26719_9_gram2_leftRows.map Grid.ofRows
private theorem box26719_9_gram2_left_eq : splitChild? row26719Orientation.signs box26719_9_gram0_right 0 0 0 7 (95342811403323) false = box26719_9_gram2_left := by decide +kernel

private def box26719_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_9_gram0_right 0 0 0 7 (95342811403323) true).map Grid.toRows)
private def box26719_9_gram2_right : Option (Grid 12) := box26719_9_gram2_rightRows.map Grid.ofRows
private theorem box26719_9_gram2_right_eq : splitChild? row26719Orientation.signs box26719_9_gram0_right 0 0 0 7 (95342811403323) true = box26719_9_gram2_right := by decide +kernel

private def box26719_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_9_gram2_left.bind (run row26719Orientation.signs 32 0x9074907274b0b48070b89253b043b081b384b152b580b480b1802180827085b7b287b175b043b082708250818231852171802180827087408720321085b7b287b38470828231b580b4802180827087408720b083b143b082708282318521b384b1845021b480218082303210b0828231218082303210b287b593218082708740))).map Grid.toRows)
private def box26719_9_gram3_run0 : Option (Grid 12) := box26719_9_gram3_run0Rows.map Grid.ofRows
private theorem box26719_9_gram3_run0_eq : (box26719_9_gram2_left.bind (run row26719Orientation.signs 32 0x9074907274b0b48070b89253b043b081b384b152b580b480b1802180827085b7b287b175b043b082708250818231852171802180827087408720321085b7b287b38470828231b580b4802180827087408720b083b143b082708282318521b384b1845021b480218082303210b0828231218082303210b287b593218082708740)) = box26719_9_gram3_run0 := by decide +kernel

private def box26719_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_9_gram3_run0.bind (run row26719Orientation.signs 32 0x9074907274b0b48070b89253b043b081b384b152b580b480b1802180827085b7b287b175b043b082708250818231852171802180827087408720321085b7b287))).map Grid.toRows)
private def box26719_9_gram3_run32 : Option (Grid 12) := box26719_9_gram3_run32Rows.map Grid.ofRows
private theorem box26719_9_gram3_run32_eq : (box26719_9_gram3_run0.bind (run row26719Orientation.signs 32 0x9074907274b0b48070b89253b043b081b384b152b580b480b1802180827085b7b287b175b043b082708250818231852171802180827087408720321085b7b287)) = box26719_9_gram3_run32 := by decide +kernel

private theorem box26719_9_gram3_run : box26719_9_gram2_left.bind (run row26719Orientation.signs 64 0x9074907274b0b48070b89253b043b081b384b152b580b480b1802180827085b7b287b175b043b082708250818231852171802180827087408720321085b7b287b38470828231b580b4802180827087408720b083b143b082708282318521b384b1845021b480218082303210b0828231218082303210b287b593218082708740) = box26719_9_gram3_run32 :=
  run_from_eq row26719Orientation.signs 32 32 0x9074907274b0b48070b89253b043b081b384b152b580b480b1802180827085b7b287b175b043b082708250818231852171802180827087408720321085b7b287b38470828231b580b4802180827087408720b083b143b082708282318521b384b1845021b480218082303210b0828231218082303210b287b593218082708740 box26719_9_gram3_run0_eq (box26719_9_gram3_run32_eq)

def box26719_9_gram3 : Tree 12 := .close 64 0x9074907274b0b48070b89253b043b081b384b152b580b480b1802180827085b7b287b175b043b082708250818231852171802180827087408720321085b7b287b38470828231b580b4802180827087408720b083b143b082708282318521b384b1845021b480218082303210b0828231218082303210b287b593218082708740
private theorem box26719_9_gram3_checked : box26719_9_gram3.checkToFrom row26719Orientation.signs (fun _ => false) box26719_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box26719_9_gram3_run (by decide +kernel)

private def box26719_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_9_gram2_right.bind (run row26719Orientation.signs 4 0x40b8b490b0729072))).map Grid.toRows)
private def box26719_9_gram4_run0 : Option (Grid 12) := box26719_9_gram4_run0Rows.map Grid.ofRows
private theorem box26719_9_gram4_run0_eq : (box26719_9_gram2_right.bind (run row26719Orientation.signs 4 0x40b8b490b0729072)) = box26719_9_gram4_run0 := by decide +kernel

private theorem box26719_9_gram4_run : box26719_9_gram2_right.bind (run row26719Orientation.signs 4 0x40b8b490b0729072) = box26719_9_gram4_run0 :=
  box26719_9_gram4_run0_eq

def box26719_9_gram4 : Tree 12 := .close 4 0x40b8b490b0729072
private theorem box26719_9_gram4_checked : box26719_9_gram4.checkToFrom row26719Orientation.signs (fun _ => false) box26719_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box26719_9_gram4_run (by decide +kernel)

def box26719_9_gram2 : Tree 12 := .split 0 0x0 0 7 (95342811403323) box26719_9_gram3 box26719_9_gram4
private theorem box26719_9_gram2_checked : box26719_9_gram2.checkToFrom row26719Orientation.signs (fun _ => false) box26719_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box26719_9_gram2_run box26719_9_gram2_left_eq box26719_9_gram2_right_eq box26719_9_gram3_checked box26719_9_gram4_checked

def box26719_9_gram0 : Tree 12 := .split 18 0xb08342b8b3849184925382303210b49898b42150b4989043804370818041853150212150 4 7 (-98736912185642) box26719_9_gram1 box26719_9_gram2
private theorem box26719_9_gram0_checked : box26719_9_gram0.checkToFrom row26719Orientation.signs (fun _ => false) box26719_9_start = true :=
  Tree.checkToFrom_split_eq box26719_9_gram0_run box26719_9_gram0_left_eq box26719_9_gram0_right_eq box26719_9_gram1_checked box26719_9_gram2_checked

def box26719_9 : CoherenceTree 12 := .box box26719_9_gram0

theorem box26719_9_checked : box26719_9.withAngles row26719Pattern row26719Orientation.signs row26719Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26719Pattern) (s := row26719Orientation.signs) (cuts := row26719Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box26719_9_gram0)
    box26719_9_start_eq box26719_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
