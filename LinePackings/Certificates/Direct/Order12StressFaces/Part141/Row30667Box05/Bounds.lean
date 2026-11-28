module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30667Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30667Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30667 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30667_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30667Pattern row30667Cuts (208959985835573, 209698857649439)))).map Grid.toRows)
def box30667_5_start : Option (Grid 12) := box30667_5_startRows.map Grid.ofRows
theorem box30667_5_start_eq : (some (angleStart row30667Pattern row30667Cuts (208959985835573, 209698857649439))) = box30667_5_start := by decide +kernel

def box30667_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30667_5_start.bind (run row30667Orientation.signs 32 0x43b75397528731b5769573856185a5b375b3a79376538672813063ba53978297329731b5769573853175ba7475b380b3a79350839273a7537653b051b4975397329773856385b185947575b3507353975487928781b586957385b475b175817575b3ba93b083508382738073a953965353b973b853b873a892b7948786b58195b093ba83))).map Grid.toRows)
def box30667_5_gram0_run0 : Option (Grid 12) := box30667_5_gram0_run0Rows.map Grid.ofRows
theorem box30667_5_gram0_run0_eq : (box30667_5_start.bind (run row30667Orientation.signs 32 0x43b75397528731b5769573856185a5b375b3a79376538672813063ba53978297329731b5769573853175ba7475b380b3a79350839273a7537653b051b4975397329773856385b185947575b3507353975487928781b586957385b475b175817575b3ba93b083508382738073a953965353b973b853b873a892b7948786b58195b093ba83)) = box30667_5_gram0_run0 := by decide +kernel

def box30667_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30667_5_gram0_run0.bind (run row30667Orientation.signs 32 0x43b75397528731b5769573856185a5b375b3a79376538672813063ba53978297329731b5769573853175ba7475b380b3a79350839273a7537653b051b497539732977385))).map Grid.toRows)
def box30667_5_gram0_run32 : Option (Grid 12) := box30667_5_gram0_run32Rows.map Grid.ofRows
theorem box30667_5_gram0_run32_eq : (box30667_5_gram0_run0.bind (run row30667Orientation.signs 32 0x43b75397528731b5769573856185a5b375b3a79376538672813063ba53978297329731b5769573853175ba7475b380b3a79350839273a7537653b051b497539732977385)) = box30667_5_gram0_run32 := by decide +kernel

def box30667_5_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30667_5_gram0_run32.bind (run row30667Orientation.signs 2 0x43b75397))).map Grid.toRows)
def box30667_5_gram0_run64 : Option (Grid 12) := box30667_5_gram0_run64Rows.map Grid.ofRows
theorem box30667_5_gram0_run64_eq : (box30667_5_gram0_run32.bind (run row30667Orientation.signs 2 0x43b75397)) = box30667_5_gram0_run64 := by decide +kernel

theorem box30667_5_gram0_run : box30667_5_start.bind (run row30667Orientation.signs 66 0x43b75397528731b5769573856185a5b375b3a79376538672813063ba53978297329731b5769573853175ba7475b380b3a79350839273a7537653b051b4975397329773856385b185947575b3507353975487928781b586957385b475b175817575b3ba93b083508382738073a953965353b973b853b873a892b7948786b58195b093ba83) = box30667_5_gram0_run64 :=
  run_from_eq row30667Orientation.signs 32 34 0x43b75397528731b5769573856185a5b375b3a79376538672813063ba53978297329731b5769573853175ba7475b380b3a79350839273a7537653b051b4975397329773856385b185947575b3507353975487928781b586957385b475b175817575b3ba93b083508382738073a953965353b973b853b873a892b7948786b58195b093ba83 box30667_5_gram0_run0_eq (run_from_eq row30667Orientation.signs 32 2 0x43b75397528731b5769573856185a5b375b3a79376538672813063ba53978297329731b5769573853175ba7475b380b3a79350839273a7537653b051b497539732977385 box30667_5_gram0_run32_eq (box30667_5_gram0_run64_eq))

def box30667_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30667Orientation.signs box30667_5_gram0_run64 0 0 1 2 (92220899289479) false).map Grid.toRows)
def box30667_5_gram0_left : Option (Grid 12) := box30667_5_gram0_leftRows.map Grid.ofRows
theorem box30667_5_gram0_left_eq : splitChild? row30667Orientation.signs box30667_5_gram0_run64 0 0 1 2 (92220899289479) false = box30667_5_gram0_left := by decide +kernel

def box30667_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30667Orientation.signs box30667_5_gram0_run64 0 0 1 2 (92220899289479) true).map Grid.toRows)
def box30667_5_gram0_right : Option (Grid 12) := box30667_5_gram0_rightRows.map Grid.ofRows
theorem box30667_5_gram0_right_eq : splitChild? row30667Orientation.signs box30667_5_gram0_run64 0 0 1 2 (92220899289479) true = box30667_5_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
