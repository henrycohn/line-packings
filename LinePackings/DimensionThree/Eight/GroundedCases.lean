module

public import LinePackings.Geometry.Gram.GroundedRotations
public import LinePackings.Census.EightCatalogueData
public import LinePackings.DimensionThree.Eight.CounterexampleCycles
import LinePackings.DimensionThree.Eight.CoherenceBound
import Mathlib.Tactic.Linarith

/-! # Grounded stress certificates for the eight-line catalogue

Isolated labels
are removed only after proving strict slack at every incident pair.
-/

@[expose] public section

namespace LinePackings.EightGroundedCases

open Census PatternStress

def entry (i : Fin eightCatalogue.size) := eightCatalogue[i.val].rotation

def case0 : GroundedRotation (entry ⟨0, by decide⟩) where
  k := 3
  fits := by decide
  lastEdge := 8
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 3, ![1, 4, 5, 2], ![false, false, false, true], ![true, true, true, true], ![0, 0, 1], ![0, 1, 2, 3]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,5,10,7,0⟩,⟨0,3,7,9,0⟩,⟨0,7,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,4,6,8,0⟩]
  flip := false
  guide := ![⟨0,0,2,7⟩, ⟨0,7,9,0⟩, ⟨0,10,7,0⟩, ⟨0,4,0,7⟩]

theorem case0_valid : case0.Valid := by decide +kernel

def case1 : GroundedRotation (entry ⟨1, by decide⟩) where
  k := 4
  fits := by decide
  lastEdge := 10
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 6, ![1, 3, 4, 5, 2], ![false, false, false, true, true], ![true, true, true, true, true], ![0, 0, 1, 2], ![0, 1, 2, 3, 4]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,13,0⟩,⟨0,9,13,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,11,2⟩,⟨6,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,2,13⟩, ⟨1,12,6,0⟩, ⟨0,8,13,0⟩, ⟨0,13,10,0⟩, ⟨0,4,0,13⟩]

theorem case1_valid : case1.Valid := by decide +kernel

def case3 : GroundedRotation (entry ⟨3, by decide⟩) where
  k := 4
  fits := by decide
  lastEdge := 10
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 3, 5, 6, 2], ![false, false, true, true, true], ![true, true, true, true, true], ![0, 1, 1, 2], ![0, 1, 2, 3, 4]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,13,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,7,7,12,3⟩]
  flip := true
  guide := ![⟨0,0,2,8⟩, ⟨1,6,0,9⟩, ⟨0,8,10,0⟩, ⟨1,12,9,0⟩, ⟨0,4,0,8⟩]

theorem case3_valid : case3.Valid := by decide +kernel

def case4 : GroundedRotation (entry ⟨4, by decide⟩) where
  k := 4
  fits := by decide
  lastEdge := 10
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 3, ![1, 4, 5, 6, 2], ![false, false, true, true, true], ![true, false, true, true, true], ![0, 1, 1, 2], ![0, 1, 2, 3, 4]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,13,0⟩,⟨0,5,13,7,0⟩,⟨0,7,7,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,4,6,11,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,2,7⟩, ⟨0,0,0,0⟩, ⟨0,7,10,0⟩, ⟨0,13,7,0⟩, ⟨0,4,0,7⟩]

theorem case4_valid : case4.Valid := by decide +kernel

def case10 : GroundedRotation (entry ⟨10, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 5, ![0, 1, 2, 4, 7, 6], ![false, false, false, false, false, true], ![true, true, true, true, true, true], ![0, 0, 1, 3, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,11,2⟩,⟨6,5,11,14,1⟩,⟨6,10,14,8,2⟩,⟨8,7,7,10,3⟩,⟨1,11,15,12,0⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,6,0,10⟩, ⟨6,2,6,11⟩, ⟨1,4,10,6⟩, ⟨6,6,11,8⟩, ⟨1,10,15,6⟩, ⟨1,12,6,10⟩]

theorem case10_valid : case10.Valid := by decide +kernel

def case11 : GroundedRotation (entry ⟨11, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7], ![false, false, false, false, false, true], ![true, true, true, true, true, true], ![0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,11,2⟩,⟨6,5,11,13,1⟩,⟨6,11,13,8,2⟩,⟨8,7,15,10,3⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,12,6,0⟩, ⟨6,2,6,13⟩, ⟨1,12,6,4⟩, ⟨6,13,8,6⟩, ⟨1,10,12,6⟩, ⟨6,6,14,13⟩]

theorem case11_valid : case11.Valid := by decide +kernel

def case13 : GroundedRotation (entry ⟨13, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 7, ![1, 3, 4, 6, 2, 5], ![false, false, false, false, true, true], ![true, true, true, true, true, true], ![0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,14,0⟩,⟨0,8,14,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,12,11,2⟩,⟨6,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨0,0,2,14⟩, ⟨1,6,0,15⟩, ⟨0,8,14,0⟩, ⟨1,15,12,0⟩, ⟨0,4,0,14⟩, ⟨0,14,10,0⟩]

theorem case13_valid : case13.Valid := by decide +kernel

def case14 : GroundedRotation (entry ⟨14, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 4, ![0, 1, 2, 5, 7, 6], ![false, false, false, false, true, true], ![true, true, true, true, true, true], ![0, 0, 2, 3, 4], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,13,0⟩,⟨0,11,13,15,0⟩,⟨0,7,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,4,14,11,1⟩,⟨6,9,11,8,2⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨1,6,0,9⟩, ⟨6,2,6,8⟩, ⟨1,4,9,6⟩, ⟨6,11,8,6⟩, ⟨6,6,14,8⟩, ⟨1,9,12,6⟩]

theorem case14_valid : case14.Valid := by decide +kernel

def case15 : GroundedRotation (entry ⟨15, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 6, 7, 5], ![false, false, false, false, false, true], ![true, true, true, true, true, true], ![0, 0, 2, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,13,0⟩,⟨0,11,13,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,8,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨11,7,7,15,3⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨1,4,9,6⟩, ⟨0,8,13,4⟩, ⟨8,15,9,4⟩, ⟨0,10,4,8⟩]

theorem case15_valid : case15.Valid := by decide +kernel

def case18 : GroundedRotation (entry ⟨18, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 6, ![1, 3, 4, 7, 5, 2], ![false, false, false, false, true, true], ![true, true, true, true, false, true], ![0, 0, 1, 2, 4], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,13,0⟩,⟨0,5,13,15,0⟩,⟨0,7,15,10,0⟩,⟨0,9,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,4,14,11,1⟩,⟨6,10,11,8,2⟩,⟨5,3,1,7,3⟩,⟨9,8,9,4,10⟩]
  flip := false
  guide := ![⟨0,0,2,13⟩, ⟨1,6,0,12⟩, ⟨0,8,13,0⟩, ⟨0,13,15,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,13⟩]

theorem case18_valid : case18.Valid := by decide +kernel

def case20 : GroundedRotation (entry ⟨20, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 6, 7], ![false, false, false, false, true, false], ![true, true, true, true, true, true], ![0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,13,2⟩,⟨6,5,13,14,1⟩,⟨8,7,7,12,3⟩,⟨1,11,15,11,0⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨1,11,6,4⟩, ⟨0,8,10,4⟩, ⟨1,4,12,11⟩, ⟨1,15,11,4⟩]

theorem case20_valid : case20.Valid := by decide +kernel

def case21 : GroundedRotation (entry ⟨21, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 3, 5, 6, 7, 2], ![false, false, true, true, false, true], ![true, true, true, false, true, true], ![0, 1, 1, 1, 2], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨5,3,1,7,3⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨8,11,7,12,4⟩,⟨1,7,15,9,0⟩]
  flip := true
  guide := ![⟨0,0,2,8⟩, ⟨1,6,0,9⟩, ⟨0,8,10,0⟩, ⟨0,0,0,0⟩, ⟨1,15,9,0⟩, ⟨0,4,0,8⟩]

theorem case21_valid : case21.Valid := by decide +kernel

def case23 : GroundedRotation (entry ⟨23, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 7, 6], ![false, false, false, false, false, true], ![true, true, true, true, true, true], ![0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,13,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,10,1⟩,⟨5,4,5,1,3⟩,⟨8,7,15,12,3⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨1,11,6,4⟩, ⟨0,8,10,4⟩, ⟨8,4,10,15⟩, ⟨1,4,12,11⟩]

theorem case23_valid : case23.Valid := by decide +kernel

def case24 : GroundedRotation (entry ⟨24, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 7, 6], ![false, false, false, false, false, true], ![true, true, true, true, true, true], ![0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,14,2⟩,⟨6,10,14,8,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,7,7,15,3⟩,⟨8,11,15,12,4⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨1,11,6,4⟩, ⟨0,8,10,4⟩, ⟨8,4,10,15⟩, ⟨1,4,12,11⟩]

theorem case24_valid : case24.Valid := by decide +kernel

def case25 : GroundedRotation (entry ⟨25, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 3, 7, 6, 2, 5], ![false, false, false, true, true, true], ![true, true, true, false, true, true], ![0, 1, 2, 3, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,10,1⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨1,7,15,9,0⟩]
  flip := true
  guide := ![⟨0,0,2,8⟩, ⟨1,6,0,9⟩, ⟨1,15,9,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,8⟩, ⟨0,8,10,0⟩]

theorem case25_valid : case25.Valid := by decide +kernel

def case27 : GroundedRotation (entry ⟨27, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7], ![false, false, false, false, false, false], ![true, true, true, true, true, true], ![0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,14,0⟩,⟨0,9,14,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨7,11,9,12,3⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨1,12,6,0⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,13,8,6⟩, ⟨6,6,11,13⟩, ⟨8,6,12,15⟩]

theorem case27_valid : case27.Valid := by decide +kernel

def case28 : GroundedRotation (entry ⟨28, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7], ![false, false, false, false, false, true], ![true, true, true, true, true, true], ![0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,15,0⟩,⟨0,10,15,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨7,8,9,12,3⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨1,12,6,0⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,13,8,6⟩, ⟨6,6,11,13⟩, ⟨8,6,12,14⟩]

theorem case28_valid : case28.Valid := by decide +kernel

def case30 : GroundedRotation (entry ⟨30, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 6, ![1, 3, 4, 7, 5, 2], ![false, false, false, false, true, true], ![true, true, true, true, false, true], ![0, 0, 1, 2, 4], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,13,0⟩,⟨0,11,13,15,0⟩,⟨0,7,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,4,14,11,1⟩,⟨9,5,5,13,1⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,13⟩, ⟨1,12,6,0⟩, ⟨0,8,13,0⟩, ⟨0,13,15,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,13⟩]

theorem case30_valid : case30.Valid := by decide +kernel

def case31 : GroundedRotation (entry ⟨31, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 2, ![0, 3, 6, 7, 4, 5], ![false, false, false, false, true, true], ![true, true, true, false, true, true], ![0, 1, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,14,2⟩,⟨6,11,14,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,9,13,8,2⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,4⟩, ⟨6,2,6,5⟩, ⟨6,5,13,2⟩, ⟨0,0,0,0⟩, ⟨0,2,8,4⟩, ⟨0,10,4,2⟩]

theorem case31_valid : case31.Valid := by decide +kernel

def case33 : GroundedRotation (entry ⟨33, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 2, ![0, 3, 7, 6, 5, 4], ![false, false, false, false, true, true], ![true, true, false, true, true, true], ![0, 1, 2, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,14,2⟩,⟨6,11,14,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨10,9,13,15,7⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,4⟩, ⟨6,2,6,5⟩, ⟨0,0,0,0⟩, ⟨6,5,13,2⟩, ⟨0,10,4,2⟩, ⟨0,2,8,4⟩]

theorem case33_valid : case33.Valid := by decide +kernel

def case37 : GroundedRotation (entry ⟨37, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 7, ![1, 3, 4, 5, 6, 2], ![false, false, false, true, true, true], ![true, true, true, true, true, true], ![0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,15,0⟩,⟨0,9,15,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨7,11,9,12,3⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,15⟩, ⟨1,14,6,0⟩, ⟨0,8,15,0⟩, ⟨0,15,10,0⟩, ⟨1,12,14,0⟩, ⟨0,4,0,15⟩]

theorem case37_valid : case37.Valid := by decide +kernel

def case38 : GroundedRotation (entry ⟨38, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7], ![false, false, false, false, false, true], ![true, true, true, true, true, true], ![0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,10,13,8,2⟩,⟨7,11,9,12,3⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,13,8,6⟩, ⟨6,6,11,13⟩, ⟨1,12,14,6⟩]

theorem case38_valid : case38.Valid := by decide +kernel

def case40 : GroundedRotation (entry ⟨40, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 6, ![1, 3, 4, 7, 5, 2], ![false, false, false, false, true, true], ![true, true, true, true, false, true], ![0, 0, 1, 2, 4], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,13,0⟩,⟨0,5,13,15,0⟩,⟨0,7,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,4,14,11,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,2,13⟩, ⟨1,6,0,12⟩, ⟨0,8,13,0⟩, ⟨0,13,15,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,13⟩]

theorem case40_valid : case40.Valid := by decide +kernel

def case47 : GroundedRotation (entry ⟨47, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 4, ![0, 2, 3, 6, 7, 5], ![false, false, false, false, false, true], ![true, true, true, true, true, true], ![0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,11,10,15,0⟩,⟨0,8,15,9,0⟩,⟨0,9,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,4,8,5,1⟩,⟨7,5,5,13,1⟩,⟨8,3,7,3,1⟩,⟨9,10,11,12,3⟩]
  flip := true
  guide := ![⟨0,0,2,9⟩, ⟨0,9,4,2⟩, ⟨6,2,6,8⟩, ⟨7,2,8,13⟩, ⟨0,15,9,2⟩, ⟨0,2,10,9⟩]

theorem case47_valid : case47.Valid := by decide +kernel

def case55 : GroundedRotation (entry ⟨55, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,4), by decide⟩, by decide +kernel⟩]
  ground := ⟨6, 7, ![0, 1, 2, 3, 4, 5], ![false, false, false, false, false, false], ![true, true, true, true, true, true], ![0, 0, 0, 1, 1], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,13,2⟩,⟨7,5,13,15,1⟩,⟨10,8,7,9,3⟩,⟨10,9,9,12,3⟩,⟨11,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨1,12,14,0⟩, ⟨7,13,15,2⟩, ⟨1,4,12,14⟩, ⟨1,12,14,6⟩, ⟨7,8,13,15⟩, ⟨7,13,15,10⟩]

theorem case55_valid : case55.Valid := by decide +kernel

def case65 : GroundedRotation (entry ⟨65, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 2, ![0, 3, 7, 6, 4, 5], ![false, false, false, true, true, true], ![true, true, false, true, true, true], ![0, 1, 1, 2, 2], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,11,10,12,0⟩,⟨0,8,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,5,8,15,1⟩,⟨8,9,3,9,4⟩,⟨8,3,7,3,1⟩,⟨1,10,14,6,0⟩,⟨6,4,13,5,1⟩]
  flip := false
  guide := ![⟨0,0,2,4⟩, ⟨6,2,6,5⟩, ⟨0,0,0,0⟩, ⟨0,12,4,2⟩, ⟨6,5,8,2⟩, ⟨0,2,10,4⟩]

theorem case65_valid : case65.Valid := by decide +kernel

def case76 : GroundedRotation (entry ⟨76, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 4, ![0, 2, 3, 6, 7, 5], ![false, false, false, false, false, true], ![true, true, true, true, true, true], ![0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,9,10,15,0⟩,⟨0,3,15,9,0⟩,⟨0,7,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,8,6,14,0⟩,⟨2,4,14,8,0⟩,⟨6,5,5,13,1⟩]
  flip := true
  guide := ![⟨0,0,2,9⟩, ⟨0,9,4,2⟩, ⟨2,8,2,6⟩, ⟨6,2,8,13⟩, ⟨0,15,9,2⟩, ⟨0,2,10,9⟩]

theorem case76_valid : case76.Valid := by decide +kernel

def case77 : GroundedRotation (entry ⟨77, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 5, 6, 7, 2, 3], ![false, false, true, true, false, true], ![true, false, true, true, true, true], ![0, 1, 1, 1, 2], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,14,0⟩,⟨2,9,14,8,0⟩,⟨6,5,8,13,1⟩,⟨6,11,13,10,2⟩,⟨8,3,15,9,1⟩,⟨1,7,9,12,0⟩,⟨9,4,11,5,1⟩]
  flip := false
  guide := ![⟨2,8,2,0⟩, ⟨0,0,0,0⟩, ⟨1,9,12,0⟩, ⟨2,14,8,0⟩, ⟨1,0,4,9⟩, ⟨1,6,0,9⟩]

theorem case77_valid : case77.Valid := by decide +kernel

def rows : List (CertifiedRotation entry) := [
  ⟨⟨0,by decide⟩,case0,case0_valid⟩,
  ⟨⟨1,by decide⟩,case1,case1_valid⟩,
  ⟨⟨3,by decide⟩,case3,case3_valid⟩,
  ⟨⟨4,by decide⟩,case4,case4_valid⟩,
  ⟨⟨10,by decide⟩,case10,case10_valid⟩,
  ⟨⟨11,by decide⟩,case11,case11_valid⟩,
  ⟨⟨13,by decide⟩,case13,case13_valid⟩,
  ⟨⟨14,by decide⟩,case14,case14_valid⟩,
  ⟨⟨15,by decide⟩,case15,case15_valid⟩,
  ⟨⟨18,by decide⟩,case18,case18_valid⟩,
  ⟨⟨20,by decide⟩,case20,case20_valid⟩,
  ⟨⟨21,by decide⟩,case21,case21_valid⟩,
  ⟨⟨23,by decide⟩,case23,case23_valid⟩,
  ⟨⟨24,by decide⟩,case24,case24_valid⟩,
  ⟨⟨25,by decide⟩,case25,case25_valid⟩,
  ⟨⟨27,by decide⟩,case27,case27_valid⟩,
  ⟨⟨28,by decide⟩,case28,case28_valid⟩,
  ⟨⟨30,by decide⟩,case30,case30_valid⟩,
  ⟨⟨31,by decide⟩,case31,case31_valid⟩,
  ⟨⟨33,by decide⟩,case33,case33_valid⟩,
  ⟨⟨37,by decide⟩,case37,case37_valid⟩,
  ⟨⟨38,by decide⟩,case38,case38_valid⟩,
  ⟨⟨40,by decide⟩,case40,case40_valid⟩,
  ⟨⟨47,by decide⟩,case47,case47_valid⟩,
  ⟨⟨55,by decide⟩,case55,case55_valid⟩,
  ⟨⟨65,by decide⟩,case65,case65_valid⟩,
  ⟨⟨76,by decide⟩,case76,case76_valid⟩,
  ⟨⟨77,by decide⟩,case77,case77_valid⟩]

def indices : List ℕ := rows.map (fun r => r.index.val)

theorem impossible {r : ℝ} (chosen : EightCounterexample r) (hr : IsRoot8 r)
    {w : EightCatalogueWitness} {e : EightCatalogueCase}
    (hentry : eightCatalogue[w.which]? = some e)
    (hmatch : w.Matches e chosen.walk.length chosen.leaf.state)
    (hi : w.which ∈ indices) : False := by
  have hb : w.which < eightCatalogue.size := by
    by_contra! h
    simp [Array.getElem?_eq_none h] at hentry
  let i : Fin eightCatalogue.size := ⟨w.which,hb⟩
  have he : eightCatalogue[i.val] = e := Option.some.inj ((Array.getElem?_eq_getElem hb).symm.trans hentry)
  subst e
  exact impossible_of_certified_rotation rows (i := i) hi chosen
    (by have := eight_coherence_gt_121_div_200 chosen.packing.val chosen.packing.property.1
        change 1/2 < coherence chosen.packing.val
        linarith) (by linarith only [hr.2.1]) (w := w.rotation) (eight_matches_iff_rotation.mp hmatch)

end LinePackings.EightGroundedCases
