module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22706 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22706_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22706Pattern row22706Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box22706_13_start : Option (Grid 12) := box22706_13_startRows.map Grid.ofRows
theorem box22706_13_start_eq : (some (angleStart row22706Pattern row22706Cuts (208590549928640, 208959985835573))) = box22706_13_start := by decide +kernel

def box22706_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_start.bind (run row22706Orientation.signs 11 0x50315021213032102153857153717351325185312130))).map Grid.toRows)
def box22706_13_gram0_run0 : Option (Grid 12) := box22706_13_gram0_run0Rows.map Grid.ofRows
theorem box22706_13_gram0_run0_eq : (box22706_13_start.bind (run row22706Orientation.signs 11 0x50315021213032102153857153717351325185312130)) = box22706_13_gram0_run0 := by decide +kernel

theorem box22706_13_gram0_run : box22706_13_start.bind (run row22706Orientation.signs 11 0x50315021213032102153857153717351325185312130) = box22706_13_gram0_run0 :=
  box22706_13_gram0_run0_eq

def box22706_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram0_run0 0 0 4 5 (113133532830165) false).map Grid.toRows)
def box22706_13_gram0_left : Option (Grid 12) := box22706_13_gram0_leftRows.map Grid.ofRows
theorem box22706_13_gram0_left_eq : splitChild? row22706Orientation.signs box22706_13_gram0_run0 0 0 4 5 (113133532830165) false = box22706_13_gram0_left := by decide +kernel

def box22706_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram0_run0 0 0 4 5 (113133532830165) true).map Grid.toRows)
def box22706_13_gram0_right : Option (Grid 12) := box22706_13_gram0_rightRows.map Grid.ofRows
theorem box22706_13_gram0_right_eq : splitChild? row22706Orientation.signs box22706_13_gram0_run0 0 0 4 5 (113133532830165) true = box22706_13_gram0_right := by decide +kernel

def box22706_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram0_left.bind (run row22706Orientation.signs 9 0x213032102153a2512130321095a4a1542153))).map Grid.toRows)
def box22706_13_gram1_run0 : Option (Grid 12) := box22706_13_gram1_run0Rows.map Grid.ofRows
theorem box22706_13_gram1_run0_eq : (box22706_13_gram0_left.bind (run row22706Orientation.signs 9 0x213032102153a2512130321095a4a1542153)) = box22706_13_gram1_run0 := by decide +kernel

theorem box22706_13_gram1_run : box22706_13_gram0_left.bind (run row22706Orientation.signs 9 0x213032102153a2512130321095a4a1542153) = box22706_13_gram1_run0 :=
  box22706_13_gram1_run0_eq

def box22706_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram1_run0 0 0 4 5 (72408647486116) false).map Grid.toRows)
def box22706_13_gram1_left : Option (Grid 12) := box22706_13_gram1_leftRows.map Grid.ofRows
theorem box22706_13_gram1_left_eq : splitChild? row22706Orientation.signs box22706_13_gram1_run0 0 0 4 5 (72408647486116) false = box22706_13_gram1_left := by decide +kernel

def box22706_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram1_run0 0 0 4 5 (72408647486116) true).map Grid.toRows)
def box22706_13_gram1_right : Option (Grid 12) := box22706_13_gram1_rightRows.map Grid.ofRows
theorem box22706_13_gram1_right_eq : splitChild? row22706Orientation.signs box22706_13_gram1_run0 0 0 4 5 (72408647486116) true = box22706_13_gram1_right := by decide +kernel

def box22706_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram1_right.bind (run row22706Orientation.signs 3 0xa341a1544351))).map Grid.toRows)
def box22706_13_gram3_run0 : Option (Grid 12) := box22706_13_gram3_run0Rows.map Grid.ofRows
theorem box22706_13_gram3_run0_eq : (box22706_13_gram1_right.bind (run row22706Orientation.signs 3 0xa341a1544351)) = box22706_13_gram3_run0 := by decide +kernel

theorem box22706_13_gram3_run : box22706_13_gram1_right.bind (run row22706Orientation.signs 3 0xa341a1544351) = box22706_13_gram3_run0 :=
  box22706_13_gram3_run0_eq

def box22706_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram3_run0 0 0 0 5 (176799051424601) false).map Grid.toRows)
def box22706_13_gram3_left : Option (Grid 12) := box22706_13_gram3_leftRows.map Grid.ofRows
theorem box22706_13_gram3_left_eq : splitChild? row22706Orientation.signs box22706_13_gram3_run0 0 0 0 5 (176799051424601) false = box22706_13_gram3_left := by decide +kernel

def box22706_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram3_run0 0 0 0 5 (176799051424601) true).map Grid.toRows)
def box22706_13_gram3_right : Option (Grid 12) := box22706_13_gram3_rightRows.map Grid.ofRows
theorem box22706_13_gram3_right_eq : splitChild? row22706Orientation.signs box22706_13_gram3_run0 0 0 0 5 (176799051424601) true = box22706_13_gram3_right := by decide +kernel

theorem box22706_13_gram7_run : box22706_13_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_13_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_13_gram3_right

def box22706_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram3_right 0 0 4 5 (92771090158140) false).map Grid.toRows)
def box22706_13_gram7_left : Option (Grid 12) := box22706_13_gram7_leftRows.map Grid.ofRows
theorem box22706_13_gram7_left_eq : splitChild? row22706Orientation.signs box22706_13_gram3_right 0 0 4 5 (92771090158140) false = box22706_13_gram7_left := by decide +kernel

def box22706_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram3_right 0 0 4 5 (92771090158140) true).map Grid.toRows)
def box22706_13_gram7_right : Option (Grid 12) := box22706_13_gram7_rightRows.map Grid.ofRows
theorem box22706_13_gram7_right_eq : splitChild? row22706Orientation.signs box22706_13_gram3_right 0 0 4 5 (92771090158140) true = box22706_13_gram7_right := by decide +kernel

def box22706_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram7_left.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
def box22706_13_gram8_run0 : Option (Grid 12) := box22706_13_gram8_run0Rows.map Grid.ofRows
theorem box22706_13_gram8_run0_eq : (box22706_13_gram7_left.bind (run row22706Orientation.signs 1 0xa154)) = box22706_13_gram8_run0 := by decide +kernel

theorem box22706_13_gram8_run : box22706_13_gram7_left.bind (run row22706Orientation.signs 1 0xa154) = box22706_13_gram8_run0 :=
  box22706_13_gram8_run0_eq

def box22706_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram8_run0 0 0 0 5 (192879518630087) false).map Grid.toRows)
def box22706_13_gram8_left : Option (Grid 12) := box22706_13_gram8_leftRows.map Grid.ofRows
theorem box22706_13_gram8_left_eq : splitChild? row22706Orientation.signs box22706_13_gram8_run0 0 0 0 5 (192879518630087) false = box22706_13_gram8_left := by decide +kernel

def box22706_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram8_run0 0 0 0 5 (192879518630087) true).map Grid.toRows)
def box22706_13_gram8_right : Option (Grid 12) := box22706_13_gram8_rightRows.map Grid.ofRows
theorem box22706_13_gram8_right_eq : splitChild? row22706Orientation.signs box22706_13_gram8_run0 0 0 0 5 (192879518630087) true = box22706_13_gram8_right := by decide +kernel

def box22706_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram8_right.bind (run row22706Orientation.signs 4 0xa732a253a3515310))).map Grid.toRows)
def box22706_13_gram16_run0 : Option (Grid 12) := box22706_13_gram16_run0Rows.map Grid.ofRows
theorem box22706_13_gram16_run0_eq : (box22706_13_gram8_right.bind (run row22706Orientation.signs 4 0xa732a253a3515310)) = box22706_13_gram16_run0 := by decide +kernel

theorem box22706_13_gram16_run : box22706_13_gram8_right.bind (run row22706Orientation.signs 4 0xa732a253a3515310) = box22706_13_gram16_run0 :=
  box22706_13_gram16_run0_eq

def box22706_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram16_run0 0 0 4 5 (82589868822128) false).map Grid.toRows)
def box22706_13_gram16_left : Option (Grid 12) := box22706_13_gram16_leftRows.map Grid.ofRows
theorem box22706_13_gram16_left_eq : splitChild? row22706Orientation.signs box22706_13_gram16_run0 0 0 4 5 (82589868822128) false = box22706_13_gram16_left := by decide +kernel

def box22706_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram16_run0 0 0 4 5 (82589868822128) true).map Grid.toRows)
def box22706_13_gram16_right : Option (Grid 12) := box22706_13_gram16_rightRows.map Grid.ofRows
theorem box22706_13_gram16_right_eq : splitChild? row22706Orientation.signs box22706_13_gram16_run0 0 0 4 5 (82589868822128) true = box22706_13_gram16_right := by decide +kernel

def box22706_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram16_left.bind (run row22706Orientation.signs 27 0xb296b9a260526540b296b9a2b29692a3b9a2a94092a390a36490a940b2a690a3a25332a0a940a640a253a051a3416490a15443514051))).map Grid.toRows)
def box22706_13_gram17_run0 : Option (Grid 12) := box22706_13_gram17_run0Rows.map Grid.ofRows
theorem box22706_13_gram17_run0_eq : (box22706_13_gram16_left.bind (run row22706Orientation.signs 27 0xb296b9a260526540b296b9a2b29692a3b9a2a94092a390a36490a940b2a690a3a25332a0a940a640a253a051a3416490a15443514051)) = box22706_13_gram17_run0 := by decide +kernel

theorem box22706_13_gram17_run : box22706_13_gram16_left.bind (run row22706Orientation.signs 27 0xb296b9a260526540b296b9a2b29692a3b9a2a94092a390a36490a940b2a690a3a25332a0a940a640a253a051a3416490a15443514051) = box22706_13_gram17_run0 :=
  box22706_13_gram17_run0_eq

def box22706_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram17_run0 0 0 0 5 (200919752232830) false).map Grid.toRows)
def box22706_13_gram17_left : Option (Grid 12) := box22706_13_gram17_leftRows.map Grid.ofRows
theorem box22706_13_gram17_left_eq : splitChild? row22706Orientation.signs box22706_13_gram17_run0 0 0 0 5 (200919752232830) false = box22706_13_gram17_left := by decide +kernel

def box22706_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram17_run0 0 0 0 5 (200919752232830) true).map Grid.toRows)
def box22706_13_gram17_right : Option (Grid 12) := box22706_13_gram17_rightRows.map Grid.ofRows
theorem box22706_13_gram17_right_eq : splitChild? row22706Orientation.signs box22706_13_gram17_run0 0 0 0 5 (200919752232830) true = box22706_13_gram17_right := by decide +kernel

def box22706_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram7_right.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
def box22706_13_gram35_run0 : Option (Grid 12) := box22706_13_gram35_run0Rows.map Grid.ofRows
theorem box22706_13_gram35_run0_eq : (box22706_13_gram7_right.bind (run row22706Orientation.signs 1 0xa154)) = box22706_13_gram35_run0 := by decide +kernel

theorem box22706_13_gram35_run : box22706_13_gram7_right.bind (run row22706Orientation.signs 1 0xa154) = box22706_13_gram35_run0 :=
  box22706_13_gram35_run0_eq

def box22706_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram35_run0 0 0 0 5 (192879518630087) false).map Grid.toRows)
def box22706_13_gram35_left : Option (Grid 12) := box22706_13_gram35_leftRows.map Grid.ofRows
theorem box22706_13_gram35_left_eq : splitChild? row22706Orientation.signs box22706_13_gram35_run0 0 0 0 5 (192879518630087) false = box22706_13_gram35_left := by decide +kernel

def box22706_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram35_run0 0 0 0 5 (192879518630087) true).map Grid.toRows)
def box22706_13_gram35_right : Option (Grid 12) := box22706_13_gram35_rightRows.map Grid.ofRows
theorem box22706_13_gram35_right_eq : splitChild? row22706Orientation.signs box22706_13_gram35_run0 0 0 0 5 (192879518630087) true = box22706_13_gram35_right := by decide +kernel

def box22706_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram35_right.bind (run row22706Orientation.signs 8 0xa73275326490a253a351405132505310))).map Grid.toRows)
def box22706_13_gram47_run0 : Option (Grid 12) := box22706_13_gram47_run0Rows.map Grid.ofRows
theorem box22706_13_gram47_run0_eq : (box22706_13_gram35_right.bind (run row22706Orientation.signs 8 0xa73275326490a253a351405132505310)) = box22706_13_gram47_run0 := by decide +kernel

theorem box22706_13_gram47_run : box22706_13_gram35_right.bind (run row22706Orientation.signs 8 0xa73275326490a253a351405132505310) = box22706_13_gram47_run0 :=
  box22706_13_gram47_run0_eq

def box22706_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram47_run0 0 0 4 5 (102952311494152) false).map Grid.toRows)
def box22706_13_gram47_left : Option (Grid 12) := box22706_13_gram47_leftRows.map Grid.ofRows
theorem box22706_13_gram47_left_eq : splitChild? row22706Orientation.signs box22706_13_gram47_run0 0 0 4 5 (102952311494152) false = box22706_13_gram47_left := by decide +kernel

def box22706_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram47_run0 0 0 4 5 (102952311494152) true).map Grid.toRows)
def box22706_13_gram47_right : Option (Grid 12) := box22706_13_gram47_rightRows.map Grid.ofRows
theorem box22706_13_gram47_right_eq : splitChild? row22706Orientation.signs box22706_13_gram47_run0 0 0 4 5 (102952311494152) true = box22706_13_gram47_right := by decide +kernel

def box22706_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram0_right.bind (run row22706Orientation.signs 14 0x54877532439084303210437521534051213032105487843021534390))).map Grid.toRows)
def box22706_13_gram70_run0 : Option (Grid 12) := box22706_13_gram70_run0Rows.map Grid.ofRows
theorem box22706_13_gram70_run0_eq : (box22706_13_gram0_right.bind (run row22706Orientation.signs 14 0x54877532439084303210437521534051213032105487843021534390)) = box22706_13_gram70_run0 := by decide +kernel

theorem box22706_13_gram70_run : box22706_13_gram0_right.bind (run row22706Orientation.signs 14 0x54877532439084303210437521534051213032105487843021534390) = box22706_13_gram70_run0 :=
  box22706_13_gram70_run0_eq

def box22706_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram70_run0 0 0 4 5 (150023637179287) false).map Grid.toRows)
def box22706_13_gram70_left : Option (Grid 12) := box22706_13_gram70_leftRows.map Grid.ofRows
theorem box22706_13_gram70_left_eq : splitChild? row22706Orientation.signs box22706_13_gram70_run0 0 0 4 5 (150023637179287) false = box22706_13_gram70_left := by decide +kernel

def box22706_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram70_run0 0 0 4 5 (150023637179287) true).map Grid.toRows)
def box22706_13_gram70_right : Option (Grid 12) := box22706_13_gram70_rightRows.map Grid.ofRows
theorem box22706_13_gram70_right_eq : splitChild? row22706Orientation.signs box22706_13_gram70_run0 0 0 4 5 (150023637179287) true = box22706_13_gram70_right := by decide +kernel

def box22706_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram70_left.bind (run row22706Orientation.signs 5 0x9541a3416490a1544051))).map Grid.toRows)
def box22706_13_gram71_run0 : Option (Grid 12) := box22706_13_gram71_run0Rows.map Grid.ofRows
theorem box22706_13_gram71_run0_eq : (box22706_13_gram70_left.bind (run row22706Orientation.signs 5 0x9541a3416490a1544051)) = box22706_13_gram71_run0 := by decide +kernel

theorem box22706_13_gram71_run : box22706_13_gram70_left.bind (run row22706Orientation.signs 5 0x9541a3416490a1544051) = box22706_13_gram71_run0 :=
  box22706_13_gram71_run0_eq

def box22706_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram71_run0 0 0 0 5 (176799051424601) false).map Grid.toRows)
def box22706_13_gram71_left : Option (Grid 12) := box22706_13_gram71_leftRows.map Grid.ofRows
theorem box22706_13_gram71_left_eq : splitChild? row22706Orientation.signs box22706_13_gram71_run0 0 0 0 5 (176799051424601) false = box22706_13_gram71_left := by decide +kernel

def box22706_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram71_run0 0 0 0 5 (176799051424601) true).map Grid.toRows)
def box22706_13_gram71_right : Option (Grid 12) := box22706_13_gram71_rightRows.map Grid.ofRows
theorem box22706_13_gram71_right_eq : splitChild? row22706Orientation.signs box22706_13_gram71_run0 0 0 0 5 (176799051424601) true = box22706_13_gram71_right := by decide +kernel

def box22706_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram71_right.bind (run row22706Orientation.signs 1 0xa051))).map Grid.toRows)
def box22706_13_gram75_run0 : Option (Grid 12) := box22706_13_gram75_run0Rows.map Grid.ofRows
theorem box22706_13_gram75_run0_eq : (box22706_13_gram71_right.bind (run row22706Orientation.signs 1 0xa051)) = box22706_13_gram75_run0 := by decide +kernel

theorem box22706_13_gram75_run : box22706_13_gram71_right.bind (run row22706Orientation.signs 1 0xa051) = box22706_13_gram75_run0 :=
  box22706_13_gram75_run0_eq

def box22706_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram75_run0 0 0 4 5 (131578585004726) false).map Grid.toRows)
def box22706_13_gram75_left : Option (Grid 12) := box22706_13_gram75_leftRows.map Grid.ofRows
theorem box22706_13_gram75_left_eq : splitChild? row22706Orientation.signs box22706_13_gram75_run0 0 0 4 5 (131578585004726) false = box22706_13_gram75_left := by decide +kernel

def box22706_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram75_run0 0 0 4 5 (131578585004726) true).map Grid.toRows)
def box22706_13_gram75_right : Option (Grid 12) := box22706_13_gram75_rightRows.map Grid.ofRows
theorem box22706_13_gram75_right_eq : splitChild? row22706Orientation.signs box22706_13_gram75_run0 0 0 4 5 (131578585004726) true = box22706_13_gram75_right := by decide +kernel

def box22706_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram75_left.bind (run row22706Orientation.signs 3 0xa354a1544351))).map Grid.toRows)
def box22706_13_gram76_run0 : Option (Grid 12) := box22706_13_gram76_run0Rows.map Grid.ofRows
theorem box22706_13_gram76_run0_eq : (box22706_13_gram75_left.bind (run row22706Orientation.signs 3 0xa354a1544351)) = box22706_13_gram76_run0 := by decide +kernel

theorem box22706_13_gram76_run : box22706_13_gram75_left.bind (run row22706Orientation.signs 3 0xa354a1544351) = box22706_13_gram76_run0 :=
  box22706_13_gram76_run0_eq

def box22706_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram76_run0 0 0 0 5 (192879518630087) false).map Grid.toRows)
def box22706_13_gram76_left : Option (Grid 12) := box22706_13_gram76_leftRows.map Grid.ofRows
theorem box22706_13_gram76_left_eq : splitChild? row22706Orientation.signs box22706_13_gram76_run0 0 0 0 5 (192879518630087) false = box22706_13_gram76_left := by decide +kernel

def box22706_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram76_run0 0 0 0 5 (192879518630087) true).map Grid.toRows)
def box22706_13_gram76_right : Option (Grid 12) := box22706_13_gram76_rightRows.map Grid.ofRows
theorem box22706_13_gram76_right_eq : splitChild? row22706Orientation.signs box22706_13_gram76_run0 0 0 0 5 (192879518630087) true = box22706_13_gram76_right := by decide +kernel

def box22706_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram76_right.bind (run row22706Orientation.signs 4 0x7532a35132505310))).map Grid.toRows)
def box22706_13_gram84_run0 : Option (Grid 12) := box22706_13_gram84_run0Rows.map Grid.ofRows
theorem box22706_13_gram84_run0_eq : (box22706_13_gram76_right.bind (run row22706Orientation.signs 4 0x7532a35132505310)) = box22706_13_gram84_run0 := by decide +kernel

theorem box22706_13_gram84_run : box22706_13_gram76_right.bind (run row22706Orientation.signs 4 0x7532a35132505310) = box22706_13_gram84_run0 :=
  box22706_13_gram84_run0_eq

def box22706_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram84_run0 0 0 4 5 (122356058917445) false).map Grid.toRows)
def box22706_13_gram84_left : Option (Grid 12) := box22706_13_gram84_leftRows.map Grid.ofRows
theorem box22706_13_gram84_left_eq : splitChild? row22706Orientation.signs box22706_13_gram84_run0 0 0 4 5 (122356058917445) false = box22706_13_gram84_left := by decide +kernel

def box22706_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram84_run0 0 0 4 5 (122356058917445) true).map Grid.toRows)
def box22706_13_gram84_right : Option (Grid 12) := box22706_13_gram84_rightRows.map Grid.ofRows
theorem box22706_13_gram84_right_eq : splitChild? row22706Orientation.signs box22706_13_gram84_run0 0 0 4 5 (122356058917445) true = box22706_13_gram84_right := by decide +kernel

def box22706_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram75_right.bind (run row22706Orientation.signs 5 0x9541a240a15491434351))).map Grid.toRows)
def box22706_13_gram101_run0 : Option (Grid 12) := box22706_13_gram101_run0Rows.map Grid.ofRows
theorem box22706_13_gram101_run0_eq : (box22706_13_gram75_right.bind (run row22706Orientation.signs 5 0x9541a240a15491434351)) = box22706_13_gram101_run0 := by decide +kernel

theorem box22706_13_gram101_run : box22706_13_gram75_right.bind (run row22706Orientation.signs 5 0x9541a240a15491434351) = box22706_13_gram101_run0 :=
  box22706_13_gram101_run0_eq

def box22706_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram101_run0 0 0 0 5 (192879518630087) false).map Grid.toRows)
def box22706_13_gram101_left : Option (Grid 12) := box22706_13_gram101_leftRows.map Grid.ofRows
theorem box22706_13_gram101_left_eq : splitChild? row22706Orientation.signs box22706_13_gram101_run0 0 0 0 5 (192879518630087) false = box22706_13_gram101_left := by decide +kernel

def box22706_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram101_run0 0 0 0 5 (192879518630087) true).map Grid.toRows)
def box22706_13_gram101_right : Option (Grid 12) := box22706_13_gram101_rightRows.map Grid.ofRows
theorem box22706_13_gram101_right_eq : splitChild? row22706Orientation.signs box22706_13_gram101_run0 0 0 0 5 (192879518630087) true = box22706_13_gram101_right := by decide +kernel

def box22706_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram101_right.bind (run row22706Orientation.signs 1 0x5310))).map Grid.toRows)
def box22706_13_gram107_run0 : Option (Grid 12) := box22706_13_gram107_run0Rows.map Grid.ofRows
theorem box22706_13_gram107_run0_eq : (box22706_13_gram101_right.bind (run row22706Orientation.signs 1 0x5310)) = box22706_13_gram107_run0 := by decide +kernel

theorem box22706_13_gram107_run : box22706_13_gram101_right.bind (run row22706Orientation.signs 1 0x5310) = box22706_13_gram107_run0 :=
  box22706_13_gram107_run0_eq

def box22706_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram107_run0 0 0 4 5 (140801111092006) false).map Grid.toRows)
def box22706_13_gram107_left : Option (Grid 12) := box22706_13_gram107_leftRows.map Grid.ofRows
theorem box22706_13_gram107_left_eq : splitChild? row22706Orientation.signs box22706_13_gram107_run0 0 0 4 5 (140801111092006) false = box22706_13_gram107_left := by decide +kernel

def box22706_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram107_run0 0 0 4 5 (140801111092006) true).map Grid.toRows)
def box22706_13_gram107_right : Option (Grid 12) := box22706_13_gram107_rightRows.map Grid.ofRows
theorem box22706_13_gram107_right_eq : splitChild? row22706Orientation.signs box22706_13_gram107_run0 0 0 4 5 (140801111092006) true = box22706_13_gram107_right := by decide +kernel

def box22706_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram70_right.bind (run row22706Orientation.signs 32 0x548797857194957497544253914375328571537143514051954150314390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975442539143753285715371435140519541439032408430548797857194957497544253914375328571537143518051405195414390324084305487978571949574975442539143753285715371435180514051954143903240843054879785719495749754753285715371435140519541439032408430548797857194975442539143753243514051954143903240843054879785957442539143435140519541a34143909140843054879785437595744051954191408430))).map Grid.toRows)
def box22706_13_gram118_run0 : Option (Grid 12) := box22706_13_gram118_run0Rows.map Grid.ofRows
theorem box22706_13_gram118_run0_eq : (box22706_13_gram70_right.bind (run row22706Orientation.signs 32 0x548797857194957497544253914375328571537143514051954150314390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975442539143753285715371435140519541439032408430548797857194957497544253914375328571537143518051405195414390324084305487978571949574975442539143753285715371435180514051954143903240843054879785719495749754753285715371435140519541439032408430548797857194975442539143753243514051954143903240843054879785957442539143435140519541a34143909140843054879785437595744051954191408430)) = box22706_13_gram118_run0 := by decide +kernel

def box22706_13_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram118_run0.bind (run row22706Orientation.signs 32 0x5487978571949574975442539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754425391437532857153714351405195414390324084305487978571949574975442539143753285715371435180514051954143903240843054879785719495749754425391437532857153714351805140519541439032408430548797857194957497547532857153714351405195414390324084305487))).map Grid.toRows)
def box22706_13_gram118_run32 : Option (Grid 12) := box22706_13_gram118_run32Rows.map Grid.ofRows
theorem box22706_13_gram118_run32_eq : (box22706_13_gram118_run0.bind (run row22706Orientation.signs 32 0x5487978571949574975442539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754425391437532857153714351405195414390324084305487978571949574975442539143753285715371435180514051954143903240843054879785719495749754425391437532857153714351805140519541439032408430548797857194957497547532857153714351405195414390324084305487)) = box22706_13_gram118_run32 := by decide +kernel

def box22706_13_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram118_run32.bind (run row22706Orientation.signs 32 0x54879785719495749754425391437532857153714351405195415031439032408430548797857194957497548093985342539143753285715371435140519541439032408430548797857194957497548093985342539143753285715371435140519541439032408430548797857194957497548093985342539143753285715371435140519541439032408430548797857194957497548093985342539143753285715371435140519541439032408430548797857194957497544253914375328571537143514051954143903240843054879785719495749754425391437532857153714351805140519541439032408430))).map Grid.toRows)
def box22706_13_gram118_run64 : Option (Grid 12) := box22706_13_gram118_run64Rows.map Grid.ofRows
theorem box22706_13_gram118_run64_eq : (box22706_13_gram118_run32.bind (run row22706Orientation.signs 32 0x54879785719495749754425391437532857153714351405195415031439032408430548797857194957497548093985342539143753285715371435140519541439032408430548797857194957497548093985342539143753285715371435140519541439032408430548797857194957497548093985342539143753285715371435140519541439032408430548797857194957497548093985342539143753285715371435140519541439032408430548797857194957497544253914375328571537143514051954143903240843054879785719495749754425391437532857153714351805140519541439032408430)) = box22706_13_gram118_run64 := by decide +kernel

def box22706_13_gram118_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram118_run64.bind (run row22706Orientation.signs 32 0x548797857194957497544253914375328571537143514051954150314390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487))).map Grid.toRows)
def box22706_13_gram118_run96 : Option (Grid 12) := box22706_13_gram118_run96Rows.map Grid.ofRows
theorem box22706_13_gram118_run96_eq : (box22706_13_gram118_run64.bind (run row22706Orientation.signs 32 0x548797857194957497544253914375328571537143514051954150314390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487)) = box22706_13_gram118_run96 := by decide +kernel

def box22706_13_gram118_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram118_run96.bind (run row22706Orientation.signs 32 0x5487978571949574975442539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754))).map Grid.toRows)
def box22706_13_gram118_run128 : Option (Grid 12) := box22706_13_gram118_run128Rows.map Grid.ofRows
theorem box22706_13_gram118_run128_eq : (box22706_13_gram118_run96.bind (run row22706Orientation.signs 32 0x5487978571949574975442539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754)) = box22706_13_gram118_run128 := by decide +kernel

def box22706_13_gram118_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram118_run128.bind (run row22706Orientation.signs 26 0x54879785719495749754425391437532857153714351405195415031439032408430548797857194957497548093985342539143))).map Grid.toRows)
def box22706_13_gram118_run160 : Option (Grid 12) := box22706_13_gram118_run160Rows.map Grid.ofRows
theorem box22706_13_gram118_run160_eq : (box22706_13_gram118_run128.bind (run row22706Orientation.signs 26 0x54879785719495749754425391437532857153714351405195415031439032408430548797857194957497548093985342539143)) = box22706_13_gram118_run160 := by decide +kernel

theorem box22706_13_gram118_run : box22706_13_gram70_right.bind (run row22706Orientation.signs 186 0x548797857194957497544253914375328571537143514051954150314390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975442539143753285715371435140519541439032408430548797857194957497544253914375328571537143518051405195414390324084305487978571949574975442539143753285715371435180514051954143903240843054879785719495749754753285715371435140519541439032408430548797857194975442539143753243514051954143903240843054879785957442539143435140519541a34143909140843054879785437595744051954191408430) = box22706_13_gram118_run160 :=
  run_from_eq row22706Orientation.signs 32 154 0x548797857194957497544253914375328571537143514051954150314390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975442539143753285715371435140519541439032408430548797857194957497544253914375328571537143518051405195414390324084305487978571949574975442539143753285715371435180514051954143903240843054879785719495749754753285715371435140519541439032408430548797857194975442539143753243514051954143903240843054879785957442539143435140519541a34143909140843054879785437595744051954191408430 box22706_13_gram118_run0_eq (run_from_eq row22706Orientation.signs 32 122 0x5487978571949574975442539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754425391437532857153714351405195414390324084305487978571949574975442539143753285715371435180514051954143903240843054879785719495749754425391437532857153714351805140519541439032408430548797857194957497547532857153714351405195414390324084305487 box22706_13_gram118_run32_eq (run_from_eq row22706Orientation.signs 32 90 0x54879785719495749754425391437532857153714351405195415031439032408430548797857194957497548093985342539143753285715371435140519541439032408430548797857194957497548093985342539143753285715371435140519541439032408430548797857194957497548093985342539143753285715371435140519541439032408430548797857194957497548093985342539143753285715371435140519541439032408430548797857194957497544253914375328571537143514051954143903240843054879785719495749754425391437532857153714351805140519541439032408430 box22706_13_gram118_run64_eq (run_from_eq row22706Orientation.signs 32 58 0x548797857194957497544253914375328571537143514051954150314390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487 box22706_13_gram118_run96_eq (run_from_eq row22706Orientation.signs 32 26 0x5487978571949574975442539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754 box22706_13_gram118_run128_eq (box22706_13_gram118_run160_eq)))))

def box22706_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram118_run160 0 0 0 5 (180706480054534) false).map Grid.toRows)
def box22706_13_gram118_left : Option (Grid 12) := box22706_13_gram118_leftRows.map Grid.ofRows
theorem box22706_13_gram118_left_eq : splitChild? row22706Orientation.signs box22706_13_gram118_run160 0 0 0 5 (180706480054534) false = box22706_13_gram118_left := by decide +kernel

def box22706_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram118_run160 0 0 0 5 (180706480054534) true).map Grid.toRows)
def box22706_13_gram118_right : Option (Grid 12) := box22706_13_gram118_rightRows.map Grid.ofRows
theorem box22706_13_gram118_right_eq : splitChild? row22706Orientation.signs box22706_13_gram118_run160 0 0 0 5 (180706480054534) true = box22706_13_gram118_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
