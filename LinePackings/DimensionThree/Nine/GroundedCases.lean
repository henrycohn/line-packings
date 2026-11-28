module

public import LinePackings.Geometry.Gram.GroundedRotations
public import LinePackings.Census.NineCatalogueData
public import LinePackings.DimensionThree.Nine.PeelingSelection
import LinePackings.DimensionThree.Nine.CoherenceBound
import Mathlib.Tactic.Linarith

/-! # Grounded stress certificates for the nine-line catalogue

Isolated labels
are removed only after proving strict slack at every incident pair.
-/

@[expose] public section

namespace LinePackings.NineGroundedCases

open Census PatternStress

abbrev entry := NineCatalogue.entry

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

def case19 : GroundedRotation (entry ⟨19, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 7, ![1, 3, 4, 5, 6, 2], ![false, false, false, true, true, true], ![true, true, true, true, true, true], ![0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,14,0⟩,⟨0,5,14,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,13,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,7,7,12,3⟩,⟨1,11,12,15,0⟩]
  flip := true
  guide := ![⟨0,0,2,14⟩, ⟨1,6,0,15⟩, ⟨0,8,14,0⟩, ⟨0,14,10,0⟩, ⟨1,12,15,0⟩, ⟨0,4,0,14⟩]

theorem case19_valid : case19.Valid := by decide +kernel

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

def case26 : GroundedRotation (entry ⟨26, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 3, ![1, 4, 5, 7, 2, 6], ![false, false, true, false, true, true], ![true, false, true, false, true, true], ![0, 1, 1, 2, 3], ![0, 3, 2, 1, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,14,0⟩,⟨0,9,14,13,0⟩,⟨0,5,13,7,0⟩,⟨0,7,7,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,4,6,11,1⟩,⟨5,3,1,7,3⟩,⟨7,11,9,10,3⟩]
  flip := false
  guide := ![⟨0,0,2,7⟩, ⟨0,0,0,0⟩, ⟨0,7,10,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,7⟩, ⟨0,13,7,0⟩]

theorem case26_valid : case26.Valid := by decide +kernel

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

def case34 : GroundedRotation (entry ⟨34, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 3, ![1, 4, 7, 5, 6, 2], ![false, false, false, true, true, true], ![true, false, true, false, true, true], ![0, 1, 1, 1, 3], ![0, 3, 2, 1, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,13,0⟩,⟨0,5,13,7,0⟩,⟨0,7,7,15,0⟩,⟨0,11,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,4,6,14,1⟩,⟨6,10,14,8,2⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,2,7⟩, ⟨0,0,0,0⟩, ⟨0,7,15,0⟩, ⟨0,0,0,0⟩, ⟨0,13,7,0⟩, ⟨0,4,0,7⟩]

theorem case34_valid : case34.Valid := by decide +kernel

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

def case56 : GroundedRotation (entry ⟨56, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,4), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 1, ![2, 5, 6, 7, 4, 3], ![false, false, false, true, true, true], ![true, true, false, false, true, true], ![0, 0, 1, 2, 3], ![0, 1, 3, 2, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,5,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨5,3,1,7,2⟩,⟨5,11,7,15,1⟩,⟨5,10,8,13,1⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,2⟩,⟨1,7,9,3,0⟩]
  flip := false
  guide := ![⟨0,0,2,4⟩, ⟨0,0,2,10⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨1,9,3,0⟩, ⟨1,6,0,3⟩]

theorem case56_valid : case56.Valid := by decide +kernel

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

def case75 : GroundedRotation (entry ⟨75, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 4, ![0, 2, 3, 5, 6, 7], ![false, false, false, true, false, false], ![true, true, true, true, false, true], ![0, 0, 1, 1, 3], ![0, 1, 2, 3, 4, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,9,10,15,0⟩,⟨0,11,15,9,0⟩,⟨0,7,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,8,0⟩,⟨6,4,8,5,1⟩,⟨9,5,5,13,1⟩,⟨11,3,7,9,1⟩,⟨7,8,11,4,3⟩]
  flip := true
  guide := ![⟨0,0,2,9⟩, ⟨0,9,4,2⟩, ⟨2,6,8,2⟩, ⟨0,2,10,9⟩, ⟨0,0,0,0⟩, ⟨0,15,9,2⟩]

theorem case75_valid : case75.Valid := by decide +kernel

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

def case79 : GroundedRotation (entry ⟨79, by decide⟩) where
  k := 5
  fits := by decide
  lastEdge := 11
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 2, ![1, 4, 5, 6, 7, 3], ![false, false, false, true, true, true], ![true, false, true, true, false, true], ![0, 0, 1, 1, 3], ![0, 4, 2, 3, 1, 5]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,3,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,8,6,14,0⟩,⟨2,7,14,11,0⟩,⟨2,4,11,5,0⟩,⟨2,5,5,13,0⟩,⟨2,9,13,8,0⟩]
  flip := true
  guide := ![⟨0,0,2,4⟩, ⟨0,0,0,0⟩, ⟨0,10,4,0⟩, ⟨1,0,4,12⟩, ⟨0,0,0,0⟩, ⟨1,0,4,6⟩]

theorem case79_valid : case79.Valid := by decide +kernel

def case87 : GroundedRotation (entry ⟨87, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 5, ![0, 1, 2, 4, 7, 8, 6], ![false, false, false, false, false, true, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 3, 4, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,11,2⟩,⟨6,5,11,17,1⟩,⟨6,11,17,14,2⟩,⟨8,7,7,10,3⟩,⟨1,10,16,12,0⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,6,0,10⟩, ⟨6,2,6,11⟩, ⟨1,4,10,6⟩, ⟨6,6,11,8⟩, ⟨6,6,11,14⟩, ⟨1,10,16,6⟩, ⟨1,12,6,10⟩]

theorem case87_valid : case87.Valid := by decide +kernel

def case91 : GroundedRotation (entry ⟨91, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 4, ![0, 1, 2, 5, 7, 8, 6], ![false, false, false, false, true, true, false], ![false, true, true, true, true, true, true], ![0, 0, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,5,14,16,1⟩,⟨6,12,16,8,2⟩,⟨8,11,7,10,4⟩,⟨1,7,15,17,0⟩,⟨1,13,17,12,0⟩,⟨1,9,12,6,0⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨6,2,6,8⟩, ⟨8,4,8,7⟩, ⟨8,7,10,8⟩, ⟨6,6,14,8⟩, ⟨6,16,8,6⟩, ⟨8,8,13,7⟩]

theorem case91_valid : case91.Valid := by decide +kernel

def case95 : GroundedRotation (entry ⟨95, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 7, ![0, 1, 2, 4, 5, 8, 6], ![false, false, false, false, false, false, true], ![true, true, false, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,5,14,16,1⟩,⟨8,12,13,10,4⟩,⟨1,13,10,15,0⟩,⟨1,7,15,17,0⟩,⟨1,9,17,12,0⟩,⟨1,11,12,6,0⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := false
  guide := ![⟨1,6,0,15⟩, ⟨6,2,6,14⟩, ⟨0,0,0,0⟩, ⟨6,6,14,8⟩, ⟨1,10,15,6⟩, ⟨1,15,17,6⟩, ⟨1,12,6,15⟩]

theorem case95_valid : case95.Valid := by decide +kernel

def case97 : GroundedRotation (entry ⟨97, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 6, ![0, 1, 2, 3, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 0, 2, 4, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,12,17,2⟩,⟨6,11,17,14,2⟩,⟨6,5,14,8,1⟩,⟨8,7,13,16,3⟩,⟨8,10,16,10,4⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,9,12,0⟩, ⟨6,8,2,12⟩, ⟨1,9,12,4⟩, ⟨1,9,12,6⟩, ⟨1,9,12,10⟩, ⟨6,12,17,8⟩, ⟨1,15,9,12⟩]

theorem case97_valid : case97.Valid := by decide +kernel

def case98 : GroundedRotation (entry ⟨98, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 5, ![0, 1, 2, 4, 7, 8, 6], ![false, false, false, false, false, false, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,13,12,17,2⟩,⟨6,9,17,11,2⟩,⟨6,5,11,14,1⟩,⟨6,11,14,8,2⟩,⟨8,10,8,16,4⟩,⟨8,7,16,10,3⟩,⟨1,12,15,12,0⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,6,0,10⟩, ⟨6,2,6,11⟩, ⟨1,4,10,6⟩, ⟨0,0,0,0⟩, ⟨1,10,15,6⟩, ⟨6,17,11,6⟩, ⟨1,12,6,10⟩]

theorem case98_valid : case98.Valid := by decide +kernel

def case99 : GroundedRotation (entry ⟨99, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 7, ![0, 1, 2, 4, 5, 8, 6], ![false, false, false, false, false, false, true], ![true, true, false, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,12,11,2⟩,⟨6,5,11,14,1⟩,⟨6,10,14,8,2⟩,⟨8,7,13,10,3⟩,⟨1,11,15,17,0⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨1,6,0,15⟩, ⟨6,2,6,14⟩, ⟨0,0,0,0⟩, ⟨6,14,8,6⟩, ⟨1,10,15,6⟩, ⟨1,15,17,6⟩, ⟨1,12,6,15⟩]

theorem case99_valid : case99.Valid := by decide +kernel

def case100 : GroundedRotation (entry ⟨100, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 6, ![0, 1, 3, 4, 7, 8, 5], ![false, false, false, false, false, false, true], ![true, false, true, true, true, true, true], ![0, 0, 1, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,12,14,2⟩,⟨6,10,14,8,2⟩,⟨8,5,16,13,1⟩,⟨8,7,13,15,3⟩,⟨8,11,15,10,4⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨1,0,4,12⟩, ⟨0,0,0,0⟩, ⟨1,12,6,4⟩, ⟨8,4,8,13⟩, ⟨8,13,15,4⟩, ⟨1,17,12,4⟩, ⟨1,4,10,12⟩]

theorem case100_valid : case100.Valid := by decide +kernel

def case102 : GroundedRotation (entry ⟨102, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 5, ![0, 1, 2, 4, 7, 8, 6], ![false, false, false, false, false, false, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,12,17,2⟩,⟨6,9,17,11,2⟩,⟨6,5,11,14,1⟩,⟨6,10,14,8,2⟩,⟨8,7,16,10,3⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,6,0,10⟩, ⟨6,2,6,11⟩, ⟨1,4,10,6⟩, ⟨0,0,0,0⟩, ⟨1,10,15,6⟩, ⟨6,17,11,6⟩, ⟨1,12,6,10⟩]

theorem case102_valid : case102.Valid := by decide +kernel

def case103 : GroundedRotation (entry ⟨103, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 3, 6, 8, 7, 5, 2], ![false, false, false, true, false, true, true], ![true, true, false, true, true, false, true], ![0, 1, 2, 2, 3, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,12,14,2⟩,⟨6,5,14,8,1⟩,⟨8,10,16,10,4⟩,⟨1,7,15,9,0⟩,⟨1,9,9,17,0⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨0,0,2,8⟩, ⟨1,6,0,9⟩, ⟨0,0,0,0⟩, ⟨1,9,17,0⟩, ⟨1,15,9,0⟩, ⟨0,0,0,0⟩, ⟨0,8,4,0⟩]

theorem case103_valid : case103.Valid := by decide +kernel

def case104 : GroundedRotation (entry ⟨104, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 5, ![0, 1, 2, 4, 8, 7, 6], ![false, false, false, false, false, true, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,11,2⟩,⟨6,5,11,16,1⟩,⟨6,12,16,8,2⟩,⟨8,11,15,7,4⟩,⟨8,7,7,10,3⟩,⟨1,13,17,12,0⟩,⟨1,10,12,6,0⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,6,0,10⟩, ⟨6,2,6,11⟩, ⟨1,4,10,6⟩, ⟨6,6,11,8⟩, ⟨1,10,17,6⟩, ⟨8,15,7,10⟩, ⟨1,12,6,10⟩]

theorem case104_valid : case104.Valid := by decide +kernel

def case106 : GroundedRotation (entry ⟨106, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7, 8], ![false, false, false, false, false, true, false], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 4, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,13,14,17,2⟩,⟨6,5,17,13,1⟩,⟨6,11,13,8,2⟩,⟨8,12,15,10,4⟩,⟨1,7,16,12,0⟩,⟨10,9,9,14,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨1,12,6,0⟩, ⟨6,2,6,13⟩, ⟨1,12,6,4⟩, ⟨6,13,8,6⟩, ⟨1,12,6,10⟩, ⟨6,6,14,13⟩, ⟨1,16,12,6⟩]

theorem case106_valid : case106.Valid := by decide +kernel

def case107 : GroundedRotation (entry ⟨107, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7, 8], ![false, false, false, false, false, true, false], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,17,2⟩,⟨6,13,17,13,2⟩,⟨6,11,13,8,2⟩,⟨8,7,15,16,3⟩,⟨8,12,16,10,4⟩,⟨9,5,5,11,1⟩,⟨9,4,9,5,1⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨1,12,6,0⟩, ⟨6,2,6,13⟩, ⟨1,12,6,4⟩, ⟨6,13,8,6⟩, ⟨1,10,12,6⟩, ⟨6,6,14,13⟩, ⟨6,17,13,6⟩]

theorem case107_valid : case107.Valid := by decide +kernel

def case109 : GroundedRotation (entry ⟨109, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7, 8], ![false, false, false, false, false, true, false], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,13,14,17,2⟩,⟨6,5,17,13,1⟩,⟨6,11,13,8,2⟩,⟨8,12,8,10,4⟩,⟨1,7,16,12,0⟩,⟨13,9,9,11,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨1,12,6,0⟩, ⟨6,2,6,13⟩, ⟨1,12,6,4⟩, ⟨6,13,8,6⟩, ⟨1,12,6,10⟩, ⟨6,6,14,13⟩, ⟨1,16,12,6⟩]

theorem case109_valid : case109.Valid := by decide +kernel

def case110 : GroundedRotation (entry ⟨110, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 5, ![0, 1, 2, 4, 6, 7, 8], ![false, false, false, false, true, true, false], ![true, true, true, false, true, true, true], ![0, 0, 1, 3, 3, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,13,14,17,2⟩,⟨6,9,17,11,2⟩,⟨6,5,11,13,1⟩,⟨6,11,13,8,2⟩,⟨8,12,8,16,4⟩,⟨8,7,16,10,3⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,6,0,10⟩, ⟨6,2,6,11⟩, ⟨1,4,10,6⟩, ⟨0,0,0,0⟩, ⟨1,10,12,6⟩, ⟨6,6,14,11⟩, ⟨6,17,11,6⟩]

theorem case110_valid : case110.Valid := by decide +kernel

def case113 : GroundedRotation (entry ⟨113, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,11,2⟩,⟨6,5,11,13,1⟩,⟨6,12,13,8,2⟩,⟨8,11,16,15,4⟩,⟨8,7,15,10,3⟩,⟨10,13,12,17,6⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,12,6,0⟩, ⟨6,2,6,13⟩, ⟨1,12,6,4⟩, ⟨6,13,8,6⟩, ⟨1,10,12,6⟩, ⟨10,6,12,17⟩, ⟨6,6,14,13⟩]

theorem case113_valid : case113.Valid := by decide +kernel

def case115 : GroundedRotation (entry ⟨115, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 5, ![0, 1, 2, 4, 8, 7, 6], ![false, false, false, false, false, true, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 3, 4, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,13,14,17,2⟩,⟨6,9,17,11,2⟩,⟨6,5,11,13,1⟩,⟨6,12,13,8,2⟩,⟨8,7,16,10,3⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩,⟨5,11,7,13,1⟩]
  flip := true
  guide := ![⟨1,6,0,10⟩, ⟨6,2,6,11⟩, ⟨1,4,10,6⟩, ⟨0,0,0,0⟩, ⟨6,17,11,6⟩, ⟨6,6,14,11⟩, ⟨1,10,12,6⟩]

theorem case115_valid : case115.Valid := by decide +kernel

def case116 : GroundedRotation (entry ⟨116, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 5, ![0, 1, 2, 4, 8, 6, 7], ![false, false, false, false, false, true, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 3, 3, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,11,2⟩,⟨6,5,11,16,1⟩,⟨6,12,16,8,2⟩,⟨8,11,8,15,4⟩,⟨8,7,15,10,3⟩,⟨1,13,17,12,0⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,6,0,10⟩, ⟨6,2,6,11⟩, ⟨1,4,10,6⟩, ⟨0,0,0,0⟩, ⟨1,10,17,6⟩, ⟨1,12,6,10⟩, ⟨6,6,14,11⟩]

theorem case116_valid : case116.Valid := by decide +kernel

def case118 : GroundedRotation (entry ⟨118, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 7, ![0, 1, 2, 4, 5, 8, 6], ![false, false, false, false, false, false, true], ![true, true, false, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,5,14,16,1⟩,⟨6,12,16,8,2⟩,⟨8,11,13,10,4⟩,⟨1,7,15,17,0⟩,⟨1,13,17,12,0⟩,⟨10,9,12,11,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := false
  guide := ![⟨1,6,0,15⟩, ⟨6,2,6,14⟩, ⟨0,0,0,0⟩, ⟨6,6,14,8⟩, ⟨1,10,15,6⟩, ⟨1,15,17,6⟩, ⟨1,12,6,15⟩]

theorem case118_valid : case118.Valid := by decide +kernel

def case121 : GroundedRotation (entry ⟨121, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 8, ![0, 1, 2, 4, 5, 6, 7], ![false, false, false, false, false, true, true], ![true, true, false, true, true, true, true], ![0, 0, 1, 2, 4, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,13,14,16,2⟩,⟨6,5,16,8,1⟩,⟨8,12,13,10,4⟩,⟨1,7,17,9,0⟩,⟨1,9,9,12,0⟩,⟨5,3,1,7,3⟩,⟨5,11,7,13,1⟩,⟨5,4,5,1,3⟩]
  flip := false
  guide := ![⟨1,6,0,17⟩, ⟨6,2,6,16⟩, ⟨0,0,0,0⟩, ⟨1,17,9,6⟩, ⟨1,10,17,6⟩, ⟨1,12,6,17⟩, ⟨6,6,14,16⟩]

theorem case121_valid : case121.Valid := by decide +kernel

def case124 : GroundedRotation (entry ⟨124, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 6, ![0, 1, 3, 4, 7, 8, 5], ![false, false, false, false, false, false, true], ![true, false, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,11,2⟩,⟨6,5,11,16,1⟩,⟨6,12,16,8,2⟩,⟨8,11,13,15,4⟩,⟨8,7,15,10,3⟩,⟨1,13,17,12,0⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨1,0,4,12⟩, ⟨0,0,0,0⟩, ⟨1,12,6,4⟩, ⟨8,4,8,13⟩, ⟨8,13,15,4⟩, ⟨1,17,12,4⟩, ⟨1,4,10,12⟩]

theorem case124_valid : case124.Valid := by decide +kernel

def case127 : GroundedRotation (entry ⟨127, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 7, ![0, 1, 2, 3, 5, 6, 8], ![false, false, false, false, false, false, true], ![false, true, true, true, true, true, true], ![0, 0, 0, 2, 4, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,14,2⟩,⟨6,13,14,16,2⟩,⟨6,10,16,8,2⟩,⟨8,5,13,7,1⟩,⟨8,7,7,15,3⟩,⟨8,12,15,10,4⟩,⟨9,11,12,9,5⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨0,0,0,0⟩, ⟨6,8,2,14⟩, ⟨8,4,8,15⟩, ⟨6,6,14,8⟩, ⟨8,15,10,8⟩, ⟨8,8,13,15⟩, ⟨6,14,16,8⟩]

theorem case127_valid : case127.Valid := by decide +kernel

def case128 : GroundedRotation (entry ⟨128, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 8, ![0, 1, 2, 3, 5, 7, 6], ![false, false, false, false, false, false, false], ![false, true, true, true, true, true, true], ![0, 0, 0, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,16,2⟩,⟨6,12,16,8,2⟩,⟨8,11,13,15,4⟩,⟨8,7,15,17,3⟩,⟨8,13,17,10,4⟩,⟨9,5,5,11,1⟩,⟨9,4,9,5,1⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨0,0,0,0⟩, ⟨6,16,8,2⟩, ⟨8,4,8,17⟩, ⟨6,16,8,6⟩, ⟨8,17,10,8⟩, ⟨6,14,16,8⟩, ⟨8,8,13,17⟩]

theorem case128_valid : case128.Valid := by decide +kernel

def case130 : GroundedRotation (entry ⟨130, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 7, ![0, 1, 2, 4, 5, 8, 6], ![false, false, false, false, false, false, true], ![true, true, false, true, true, true, true], ![0, 0, 1, 2, 3, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,5,14,16,1⟩,⟨6,12,16,8,2⟩,⟨8,11,8,10,4⟩,⟨1,7,15,17,0⟩,⟨1,13,17,12,0⟩,⟨10,9,9,11,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := false
  guide := ![⟨1,6,0,15⟩, ⟨6,2,6,14⟩, ⟨0,0,0,0⟩, ⟨6,6,14,8⟩, ⟨1,10,15,6⟩, ⟨1,15,17,6⟩, ⟨1,12,6,15⟩]

theorem case130_valid : case130.Valid := by decide +kernel

def case131 : GroundedRotation (entry ⟨131, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 5, ![0, 1, 2, 4, 8, 6, 7], ![false, false, false, false, false, true, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 3, 4, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,11,2⟩,⟨6,5,11,16,1⟩,⟨6,12,16,8,2⟩,⟨8,7,15,10,3⟩,⟨1,13,17,12,0⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩,⟨5,11,7,13,1⟩]
  flip := true
  guide := ![⟨1,6,0,10⟩, ⟨6,2,6,11⟩, ⟨1,4,10,6⟩, ⟨0,0,0,0⟩, ⟨1,10,17,6⟩, ⟨1,12,6,10⟩, ⟨6,6,14,11⟩]

theorem case131_valid : case131.Valid := by decide +kernel

def case133 : GroundedRotation (entry ⟨133, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,11,2⟩,⟨6,5,11,13,1⟩,⟨6,11,13,16,2⟩,⟨6,12,16,8,2⟩,⟨8,7,15,10,3⟩,⟨10,13,17,14,6⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,12,6,0⟩, ⟨6,2,6,13⟩, ⟨1,12,6,4⟩, ⟨0,0,0,0⟩, ⟨1,10,12,6⟩, ⟨6,13,16,6⟩, ⟨6,6,14,13⟩]

theorem case133_valid : case133.Valid := by decide +kernel

def case135 : GroundedRotation (entry ⟨135, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 7, ![0, 1, 2, 4, 5, 8, 6], ![false, false, false, false, false, false, true], ![true, true, false, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,5,14,16,1⟩,⟨8,11,13,10,4⟩,⟨1,7,15,17,0⟩,⟨1,9,17,12,0⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := false
  guide := ![⟨1,6,0,15⟩, ⟨6,2,6,14⟩, ⟨0,0,0,0⟩, ⟨6,6,14,8⟩, ⟨1,10,15,6⟩, ⟨1,15,17,6⟩, ⟨1,12,6,15⟩]

theorem case135_valid : case135.Valid := by decide +kernel

def case136 : GroundedRotation (entry ⟨136, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨5, 8, ![0, 1, 2, 3, 4, 6, 7], ![false, false, false, false, false, false, false], ![true, true, true, true, true, true, true], ![0, 0, 0, 1, 3, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,11,2⟩,⟨6,5,11,16,1⟩,⟨8,11,13,15,4⟩,⟨8,7,15,10,3⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,10,17,0⟩, ⟨6,11,16,2⟩, ⟨1,4,10,17⟩, ⟨1,10,17,6⟩, ⟨6,11,16,8⟩, ⟨1,10,17,12⟩, ⟨6,14,11,16⟩]

theorem case136_valid : case136.Valid := by decide +kernel

def case138 : GroundedRotation (entry ⟨138, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 3, ![0, 1, 4, 8, 7, 6, 5], ![false, false, false, false, false, true, true], ![true, false, true, false, true, true, true], ![0, 1, 2, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,14,2⟩,⟨6,11,14,16,2⟩,⟨8,5,13,7,1⟩,⟨8,7,7,15,3⟩,⟨8,10,15,10,4⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨1,0,4,6⟩, ⟨0,0,0,0⟩, ⟨8,4,8,7⟩, ⟨0,0,0,0⟩, ⟨8,7,15,4⟩, ⟨1,12,6,4⟩, ⟨1,4,10,6⟩]

theorem case138_valid : case138.Valid := by decide +kernel

def case142 : GroundedRotation (entry ⟨142, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7, 8], ![false, false, false, false, false, true, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,9,16,11,2⟩,⟨6,5,11,13,1⟩,⟨6,12,13,8,2⟩,⟨8,13,15,17,4⟩,⟨8,7,17,10,3⟩,⟨1,10,12,6,0⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,12,6,0⟩, ⟨6,2,6,13⟩, ⟨1,12,6,4⟩, ⟨6,13,8,6⟩, ⟨1,10,12,6⟩, ⟨10,6,12,14⟩, ⟨6,6,16,13⟩]

theorem case142_valid : case142.Valid := by decide +kernel

def case144 : GroundedRotation (entry ⟨144, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7, 8], ![false, false, false, false, false, true, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 2, 3, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,9,16,11,2⟩,⟨6,5,11,13,1⟩,⟨6,12,13,15,2⟩,⟨6,13,15,8,2⟩,⟨8,7,17,10,3⟩,⟨1,10,12,6,0⟩,⟨9,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,12,6,0⟩, ⟨6,2,6,13⟩, ⟨1,12,6,4⟩, ⟨0,0,0,0⟩, ⟨1,10,12,6⟩, ⟨6,13,15,6⟩, ⟨6,6,16,13⟩]

theorem case144_valid : case144.Valid := by decide +kernel

def case187 : GroundedRotation (entry ⟨187, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 7, ![1, 3, 4, 6, 5, 2, 8], ![false, false, false, false, true, true, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 2, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,14,0⟩,⟨0,11,14,16,0⟩,⟨0,7,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,12,17,2⟩,⟨6,4,17,11,1⟩,⟨6,9,11,8,2⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨0,0,2,14⟩, ⟨1,6,0,15⟩, ⟨0,8,14,0⟩, ⟨1,15,12,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,14⟩, ⟨0,14,16,0⟩]

theorem case187_valid : case187.Valid := by decide +kernel

def case189 : GroundedRotation (entry ⟨189, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 6, 8, 7, 5], ![false, false, false, false, true, false, true], ![true, true, true, true, true, true, true], ![0, 0, 2, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,16,0⟩,⟨0,10,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,12,14,2⟩,⟨6,9,14,8,2⟩,⟨5,3,1,7,3⟩,⟨5,7,7,13,1⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨1,4,9,6⟩, ⟨1,4,9,12⟩, ⟨0,8,16,4⟩, ⟨8,15,9,4⟩, ⟨0,10,4,8⟩]

theorem case189_valid : case189.Valid := by decide +kernel

def case191 : GroundedRotation (entry ⟨191, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 7, 6, 5, 8], ![false, false, false, false, false, true, true], ![true, true, true, true, true, true, true], ![0, 0, 2, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,16,0⟩,⟨0,12,16,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,14,2⟩,⟨6,13,14,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,8,1⟩,⟨12,9,13,15,7⟩,⟨7,3,7,3,1⟩,⟨1,11,9,12,0⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨1,4,9,6⟩, ⟨6,5,8,14⟩, ⟨1,4,9,12⟩, ⟨0,10,4,8⟩, ⟨0,8,16,4⟩]

theorem case191_valid : case191.Valid := by decide +kernel

def case194 : GroundedRotation (entry ⟨194, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 7, 8, 5, 6], ![false, false, false, false, true, true, false], ![true, true, true, true, true, true, true], ![0, 0, 2, 3, 4, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,13,0⟩,⟨0,12,13,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,8,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,13,1⟩,⟨5,4,5,1,3⟩,⟨8,7,15,9,3⟩,⟨10,13,12,17,6⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨1,4,9,6⟩, ⟨8,15,9,4⟩, ⟨8,9,4,16⟩, ⟨0,10,4,8⟩, ⟨0,8,13,4⟩]

theorem case194_valid : case194.Valid := by decide +kernel

def case195 : GroundedRotation (entry ⟨195, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 6, 8, 5, 7], ![false, false, false, false, true, true, false], ![true, true, true, true, false, true, true], ![0, 0, 2, 3, 4, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,13,0⟩,⟨0,11,13,16,0⟩,⟨0,12,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,8,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨11,7,7,15,3⟩,⟨10,13,17,14,6⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨1,4,9,6⟩, ⟨0,8,13,4⟩, ⟨0,0,0,0⟩, ⟨0,10,4,8⟩, ⟨8,15,9,4⟩]

theorem case195_valid : case195.Valid := by decide +kernel

def case196 : GroundedRotation (entry ⟨196, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 6, 7, 8, 5], ![false, false, false, false, false, true, true], ![true, true, true, true, true, true, true], ![0, 0, 2, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,11,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,8,2⟩,⟨12,5,8,13,1⟩,⟨11,7,7,15,3⟩,⟨1,13,9,12,0⟩,⟨10,4,17,11,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨1,4,9,6⟩, ⟨1,4,9,12⟩, ⟨8,15,9,4⟩, ⟨0,8,16,4⟩, ⟨0,10,4,8⟩]

theorem case196_valid : case196.Valid := by decide +kernel

def case199 : GroundedRotation (entry ⟨199, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 6, 8, 7, 5], ![false, false, false, false, true, false, true], ![true, true, true, true, true, true, true], ![0, 0, 2, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,16,0⟩,⟨0,12,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,8,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,13,1⟩,⟨5,4,5,1,3⟩,⟨8,7,15,9,3⟩,⟨1,13,17,12,0⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨1,4,9,6⟩, ⟨1,4,9,12⟩, ⟨0,8,16,4⟩, ⟨8,15,9,4⟩, ⟨0,10,4,8⟩]

theorem case199_valid : case199.Valid := by decide +kernel

def case200 : GroundedRotation (entry ⟨200, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 6, ![1, 3, 4, 7, 5, 2, 8], ![false, false, false, false, true, true, true], ![true, true, true, false, false, true, true], ![0, 0, 1, 2, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,13,0⟩,⟨0,11,13,16,0⟩,⟨0,13,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,12,14,8,2⟩,⟨5,3,1,7,3⟩,⟨5,9,8,5,1⟩,⟨5,4,5,1,3⟩,⟨11,7,7,15,3⟩]
  flip := false
  guide := ![⟨0,0,2,13⟩, ⟨1,12,6,0⟩, ⟨0,8,13,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,13⟩, ⟨0,13,16,0⟩]

theorem case200_valid : case200.Valid := by decide +kernel

def case202 : GroundedRotation (entry ⟨202, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 6, 7, 5, 8], ![false, false, false, false, false, true, false], ![true, true, true, true, false, true, true], ![0, 0, 2, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,13,0⟩,⟨0,11,13,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,12,14,8,2⟩,⟨5,3,1,7,3⟩,⟨5,9,8,5,1⟩,⟨5,4,5,1,3⟩,⟨11,7,7,15,3⟩,⟨11,13,15,17,7⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨1,4,9,6⟩, ⟨0,8,13,4⟩, ⟨0,0,0,0⟩, ⟨0,10,4,8⟩, ⟨8,17,9,4⟩]

theorem case202_valid : case202.Valid := by decide +kernel

def case205 : GroundedRotation (entry ⟨205, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 7, 6, 8, 5], ![false, false, false, false, false, false, true], ![true, true, true, false, true, true, true], ![0, 0, 2, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,13,0⟩,⟨0,12,13,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,13,14,16,2⟩,⟨6,9,16,8,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,13,1⟩,⟨5,4,5,1,3⟩,⟨12,7,15,17,3⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨1,4,9,6⟩, ⟨0,0,0,0⟩, ⟨0,8,13,4⟩, ⟨8,17,9,4⟩, ⟨0,10,4,8⟩]

theorem case205_valid : case205.Valid := by decide +kernel

def case206 : GroundedRotation (entry ⟨206, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 6, 7, 8, 5], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 2, 2, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,13,0⟩,⟨0,12,13,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,9,16,8,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨12,13,7,15,10⟩,⟨8,7,17,9,3⟩,⟨1,10,12,6,0⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨1,4,9,6⟩, ⟨0,8,13,4⟩, ⟨8,9,4,15⟩, ⟨8,17,9,4⟩, ⟨0,10,4,8⟩]

theorem case206_valid : case206.Valid := by decide +kernel

def case208 : GroundedRotation (entry ⟨208, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 6, 7, 8, 5], ![false, false, false, false, false, false, true], ![true, true, true, true, false, true, true], ![0, 0, 2, 2, 2, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,13,0⟩,⟨0,12,13,15,0⟩,⟨0,13,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,9,16,8,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨13,7,7,17,3⟩,⟨1,10,12,6,0⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨1,4,9,6⟩, ⟨0,8,13,4⟩, ⟨0,0,0,0⟩, ⟨8,17,9,4⟩, ⟨0,10,4,8⟩]

theorem case208_valid : case208.Valid := by decide +kernel

def case240 : GroundedRotation (entry ⟨240, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 8, ![1, 3, 4, 5, 6, 7, 2], ![false, false, false, true, true, false, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 1, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,16,0⟩,⟨0,5,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,13,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,7,7,12,3⟩,⟨1,11,15,17,0⟩]
  flip := true
  guide := ![⟨0,0,2,16⟩, ⟨1,6,0,17⟩, ⟨0,8,16,0⟩, ⟨0,16,10,0⟩, ⟨0,0,0,0⟩, ⟨1,15,17,0⟩, ⟨0,4,0,16⟩]

theorem case240_valid : case240.Valid := by decide +kernel

def case242 : GroundedRotation (entry ⟨242, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 6, 7, 8], ![false, false, false, false, true, false, false], ![true, true, true, true, true, false, true], ![0, 0, 1, 2, 2, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨12,5,16,10,1⟩,⟨8,11,7,12,4⟩,⟨1,13,17,11,0⟩,⟨1,9,11,6,0⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨11,7,7,15,3⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨1,11,6,4⟩, ⟨0,8,10,4⟩, ⟨1,4,12,11⟩, ⟨0,0,0,0⟩, ⟨1,17,11,4⟩]

theorem case242_valid : case242.Valid := by decide +kernel

def case243 : GroundedRotation (entry ⟨243, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 8, ![1, 3, 4, 5, 6, 7, 2], ![false, false, false, true, true, false, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 1, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,5,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨5,3,1,7,3⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨8,11,7,12,4⟩,⟨1,13,15,17,0⟩,⟨3,7,3,7,1⟩]
  flip := true
  guide := ![⟨0,0,2,16⟩, ⟨1,6,0,17⟩, ⟨0,8,16,0⟩, ⟨0,16,10,0⟩, ⟨0,0,0,0⟩, ⟨1,15,17,0⟩, ⟨0,4,0,16⟩]

theorem case243_valid : case243.Valid := by decide +kernel

def case245 : GroundedRotation (entry ⟨245, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 6, 7, 8], ![false, false, false, false, true, false, false], ![true, true, true, true, true, false, true], ![0, 0, 1, 2, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,5,14,16,1⟩,⟨8,11,7,12,4⟩,⟨1,7,15,17,0⟩,⟨1,13,17,11,0⟩,⟨1,9,11,6,0⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨1,11,6,4⟩, ⟨0,8,10,4⟩, ⟨1,4,12,11⟩, ⟨0,0,0,0⟩, ⟨1,17,11,4⟩]

theorem case245_valid : case245.Valid := by decide +kernel

def case248 : GroundedRotation (entry ⟨248, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 7, 6, 8], ![false, false, false, false, false, true, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,12,14,8,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,10,1⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨8,13,16,12,4⟩,⟨3,7,3,7,1⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨1,11,6,4⟩, ⟨0,8,10,4⟩, ⟨0,0,0,0⟩, ⟨1,4,12,11⟩, ⟨8,4,10,16⟩]

theorem case248_valid : case248.Valid := by decide +kernel

def case251 : GroundedRotation (entry ⟨251, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 7, 8, 6], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,16,0⟩,⟨0,5,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,14,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,7,7,15,3⟩,⟨8,11,15,12,4⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨1,11,6,4⟩, ⟨0,10,4,8⟩, ⟨8,4,10,15⟩, ⟨0,16,10,4⟩, ⟨1,4,12,11⟩]

theorem case251_valid : case251.Valid := by decide +kernel

def case252 : GroundedRotation (entry ⟨252, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 7, 8, 6], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,16,0⟩,⟨0,5,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,14,2⟩,⟨10,13,14,16,8⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,7,7,15,3⟩,⟨8,12,15,12,4⟩,⟨4,11,17,9,1⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨1,11,6,4⟩, ⟨0,10,4,8⟩, ⟨8,4,10,15⟩, ⟨0,16,10,4⟩, ⟨1,4,12,11⟩]

theorem case252_valid : case252.Valid := by decide +kernel

def case254 : GroundedRotation (entry ⟨254, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 8, ![1, 3, 4, 7, 6, 2, 5], ![false, false, false, false, true, true, true], ![true, true, true, true, false, true, true], ![0, 0, 2, 3, 4, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,5,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,10,1⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨1,13,15,17,0⟩,⟨3,7,3,7,1⟩]
  flip := true
  guide := ![⟨0,0,2,16⟩, ⟨1,6,0,17⟩, ⟨0,8,16,0⟩, ⟨1,15,17,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,16⟩, ⟨0,16,10,0⟩]

theorem case254_valid : case254.Valid := by decide +kernel

def case255 : GroundedRotation (entry ⟨255, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 3, 7, 8, 6, 2, 5], ![false, false, false, false, true, true, true], ![true, true, false, true, false, true, true], ![0, 1, 2, 3, 4, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,12,14,8,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,10,1⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨1,13,17,9,0⟩,⟨3,7,3,7,1⟩]
  flip := true
  guide := ![⟨0,0,2,8⟩, ⟨1,6,0,9⟩, ⟨0,0,0,0⟩, ⟨1,17,9,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,8⟩, ⟨0,8,10,0⟩]

theorem case255_valid : case255.Valid := by decide +kernel

def case256 : GroundedRotation (entry ⟨256, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 7, 8, 6], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,14,2⟩,⟨6,10,14,8,2⟩,⟨11,5,16,10,1⟩,⟨8,7,7,15,3⟩,⟨8,13,15,12,4⟩,⟨1,12,17,11,0⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨1,11,6,4⟩, ⟨0,8,10,4⟩, ⟨8,4,10,15⟩, ⟨1,17,11,4⟩, ⟨1,4,12,11⟩]

theorem case256_valid : case256.Valid := by decide +kernel

def case258 : GroundedRotation (entry ⟨258, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 7, 8, 6], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,16,2⟩,⟨6,12,16,8,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,10,1⟩,⟨5,4,5,1,3⟩,⟨8,7,15,17,3⟩,⟨8,13,17,12,4⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨1,11,6,4⟩, ⟨0,8,10,4⟩, ⟨8,4,10,15⟩, ⟨8,4,10,17⟩, ⟨1,4,12,11⟩]

theorem case258_valid : case258.Valid := by decide +kernel

def case259 : GroundedRotation (entry ⟨259, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 7, 8, 6], ![false, false, false, false, false, false, true], ![true, true, true, true, true, false, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,14,2⟩,⟨6,11,14,16,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,7,7,15,3⟩,⟨8,10,15,12,4⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨1,11,6,4⟩, ⟨0,8,10,4⟩, ⟨8,4,10,15⟩, ⟨0,0,0,0⟩, ⟨1,4,12,11⟩]

theorem case259_valid : case259.Valid := by decide +kernel

def case262 : GroundedRotation (entry ⟨262, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 8, ![0, 1, 2, 4, 5, 6, 7], ![false, false, false, false, false, false, true], ![true, true, false, true, true, true, true], ![0, 0, 1, 2, 2, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,13,14,16,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,10,1⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨8,12,10,12,4⟩,⟨1,7,17,9,0⟩]
  flip := false
  guide := ![⟨1,6,0,17⟩, ⟨6,2,6,16⟩, ⟨0,0,0,0⟩, ⟨1,17,9,6⟩, ⟨1,11,6,17⟩, ⟨1,12,17,6⟩, ⟨6,6,14,16⟩]

theorem case262_valid : case262.Valid := by decide +kernel

def case263 : GroundedRotation (entry ⟨263, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 8, ![0, 1, 2, 4, 5, 6, 7], ![false, false, false, false, false, false, true], ![true, true, false, true, true, true, true], ![0, 0, 1, 2, 2, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,13,14,16,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,10,1⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨1,12,12,17,0⟩,⟨1,7,17,9,0⟩]
  flip := false
  guide := ![⟨1,6,0,17⟩, ⟨6,2,6,16⟩, ⟨0,0,0,0⟩, ⟨1,17,9,6⟩, ⟨1,11,6,17⟩, ⟨1,12,17,6⟩, ⟨6,6,14,16⟩]

theorem case263_valid : case263.Valid := by decide +kernel

def case264 : GroundedRotation (entry ⟨264, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 7, 8, 6], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,13,2⟩,⟨6,5,13,16,1⟩,⟨8,11,10,15,4⟩,⟨8,7,15,12,3⟩,⟨1,13,17,11,0⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨1,11,6,4⟩, ⟨0,8,10,4⟩, ⟨8,4,10,15⟩, ⟨1,17,11,4⟩, ⟨1,4,12,11⟩]

theorem case264_valid : case264.Valid := by decide +kernel

def case265 : GroundedRotation (entry ⟨265, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 3, 7, 8, 6, 2, 5], ![false, false, false, false, true, true, true], ![true, true, false, true, false, true, true], ![0, 1, 1, 2, 4, 4], ![0, 1, 4, 3, 2, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨5,3,1,7,3⟩,⟨5,12,7,10,1⟩,⟨5,10,14,13,1⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨1,13,15,17,0⟩,⟨1,7,17,9,0⟩]
  flip := true
  guide := ![⟨0,0,2,8⟩, ⟨1,6,0,9⟩, ⟨0,0,0,0⟩, ⟨1,17,9,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,8⟩, ⟨0,8,10,0⟩]

theorem case265_valid : case265.Valid := by decide +kernel

def case267 : GroundedRotation (entry ⟨267, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 3, ![0, 2, 5, 6, 7, 8, 4], ![false, false, false, false, true, true, true], ![true, false, true, true, true, false, true], ![0, 1, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,16,0⟩,⟨0,9,16,13,0⟩,⟨0,5,13,7,0⟩,⟨0,7,7,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,4,6,11,1⟩,⟨5,3,1,7,3⟩,⟨7,11,9,15,3⟩]
  flip := true
  guide := ![⟨0,0,2,7⟩, ⟨0,0,0,0⟩, ⟨0,7,10,2⟩, ⟨0,13,7,2⟩, ⟨6,2,6,14⟩, ⟨0,0,0,0⟩, ⟨0,2,8,7⟩]

theorem case267_valid : case267.Valid := by decide +kernel

def case268 : GroundedRotation (entry ⟨268, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 6, 5, 7, 8], ![false, false, false, false, true, true, true], ![true, true, false, true, true, true, true], ![0, 0, 2, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,16,0⟩,⟨0,9,16,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨7,11,9,15,3⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨0,0,0,0⟩, ⟨6,5,13,8⟩, ⟨0,10,4,8⟩, ⟨6,14,8,5⟩, ⟨0,8,16,4⟩]

theorem case268_valid : case268.Valid := by decide +kernel

def case269 : GroundedRotation (entry ⟨269, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 5, ![0, 2, 3, 6, 7, 8, 4], ![false, false, false, false, true, true, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,11,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,11,2⟩,⟨6,9,11,14,2⟩,⟨11,7,7,10,3⟩,⟨11,5,13,7,1⟩,⟨8,13,15,12,4⟩,⟨10,4,17,11,1⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,10⟩, ⟨0,10,4,2⟩, ⟨6,2,6,11⟩, ⟨0,0,0,0⟩, ⟨6,11,14,2⟩, ⟨0,16,10,2⟩, ⟨0,2,8,10⟩]

theorem case269_valid : case269.Valid := by decide +kernel

def case270 : GroundedRotation (entry ⟨270, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 3, ![0, 2, 5, 6, 8, 4, 7], ![false, false, false, false, false, true, true], ![true, false, true, true, false, true, true], ![0, 1, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,13,0⟩,⟨0,5,13,7,0⟩,⟨0,11,7,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨12,9,17,13,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨11,7,7,15,3⟩,⟨11,13,15,16,7⟩]
  flip := true
  guide := ![⟨0,0,2,7⟩, ⟨0,0,0,0⟩, ⟨0,7,10,2⟩, ⟨0,13,7,2⟩, ⟨0,0,0,0⟩, ⟨0,2,8,7⟩, ⟨6,2,6,14⟩]

theorem case270_valid : case270.Valid := by decide +kernel

def case273 : GroundedRotation (entry ⟨273, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 7, ![0, 1, 2, 4, 5, 6, 8], ![false, false, false, false, false, false, false], ![false, true, false, true, true, true, true], ![0, 0, 1, 2, 2, 4], ![2, 1, 0, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨12,13,7,10,8⟩,⟨12,9,17,13,5⟩,⟨12,5,13,7,1⟩,⟨8,11,16,12,4⟩,⟨13,7,7,15,3⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨6,2,6,14⟩, ⟨0,0,0,0⟩, ⟨6,6,14,8⟩, ⟨10,6,11,14⟩, ⟨11,6,12,15⟩, ⟨10,17,14,6⟩]

theorem case273_valid : case273.Valid := by decide +kernel

def case274 : GroundedRotation (entry ⟨274, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 3, ![0, 2, 5, 6, 7, 8, 4], ![false, false, false, false, true, true, true], ![true, false, true, true, true, false, true], ![0, 1, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,9,16,13,0⟩,⟨0,5,13,7,0⟩,⟨0,11,7,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩,⟨11,7,7,15,3⟩,⟨8,13,15,17,4⟩]
  flip := true
  guide := ![⟨0,0,2,7⟩, ⟨0,0,0,0⟩, ⟨0,7,10,2⟩, ⟨0,13,7,2⟩, ⟨6,2,6,14⟩, ⟨0,0,0,0⟩, ⟨0,2,8,7⟩]

theorem case274_valid : case274.Valid := by decide +kernel

def case275 : GroundedRotation (entry ⟨275, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨5, 8, ![0, 1, 2, 3, 4, 6, 7], ![false, false, false, false, false, false, false], ![true, true, true, true, true, true, true], ![0, 0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,16,0⟩,⟨0,12,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨9,5,5,13,1⟩,⟨9,4,11,5,1⟩,⟨12,13,7,10,13⟩,⟨8,7,15,9,3⟩,⟨8,11,17,12,4⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨0,16,10,0⟩, ⟨0,16,10,2⟩, ⟨0,16,10,4⟩, ⟨11,17,11,6⟩, ⟨0,8,16,10⟩, ⟨8,17,12,10⟩, ⟨8,10,15,17⟩]

theorem case275_valid : case275.Valid := by decide +kernel

def case278 : GroundedRotation (entry ⟨278, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 4, ![0, 1, 2, 5, 6, 7, 8], ![false, false, false, false, false, true, true], ![false, true, false, true, true, true, true], ![0, 0, 2, 2, 3, 4], ![2, 1, 0, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,16,2⟩,⟨12,13,7,10,8⟩,⟨12,5,13,7,1⟩,⟨8,7,15,17,3⟩,⟨8,11,17,12,4⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨6,2,6,8⟩, ⟨0,0,0,0⟩, ⟨11,9,11,6⟩, ⟨11,6,12,9⟩, ⟨6,6,14,8⟩, ⟨6,16,8,6⟩]

theorem case278_valid : case278.Valid := by decide +kernel

def case280 : GroundedRotation (entry ⟨280, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 5, ![0, 1, 2, 3, 6, 7, 8], ![false, false, false, false, false, false, true], ![false, true, true, true, true, true, true], ![0, 0, 0, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,16,0⟩,⟨0,13,16,15,0⟩,⟨0,12,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,11,2⟩,⟨9,5,5,13,1⟩,⟨9,4,11,5,1⟩,⟨12,7,7,10,3⟩,⟨8,10,17,12,4⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨0,2,8,10⟩, ⟨0,10,4,8⟩, ⟨6,6,11,8⟩, ⟨8,10,9,12⟩, ⟨0,15,10,8⟩, ⟨0,8,16,10⟩]

theorem case280_valid : case280.Valid := by decide +kernel

def case283 : GroundedRotation (entry ⟨283, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,11,16,15,0⟩,⟨0,10,15,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨7,13,9,12,3⟩,⟨7,3,7,3,1⟩,⟨1,8,12,6,0⟩]
  flip := true
  guide := ![⟨1,12,6,0⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,13,8,6⟩, ⟨6,6,11,13⟩, ⟨8,6,12,17⟩, ⟨8,6,12,14⟩]

theorem case283_valid : case283.Valid := by decide +kernel

def case284 : GroundedRotation (entry ⟨284, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 6, 5, 7, 8], ![false, false, false, false, true, false, true], ![true, true, false, true, true, true, true], ![0, 0, 2, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,10,16,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,11,13,15,2⟩,⟨7,13,9,14,3⟩,⟨7,8,14,12,3⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨0,0,0,0⟩, ⟨6,5,13,8⟩, ⟨0,10,4,8⟩, ⟨6,15,8,5⟩, ⟨0,8,16,4⟩]

theorem case284_valid : case284.Valid := by decide +kernel

def case287 : GroundedRotation (entry ⟨287, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 3, ![1, 4, 8, 7, 5, 6, 2], ![false, false, false, true, true, true, true], ![true, false, false, true, true, true, true], ![0, 1, 1, 2, 2, 4], ![0, 2, 1, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,15,0⟩,⟨0,11,15,7,0⟩,⟨0,7,7,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,4,6,11,1⟩,⟨6,9,11,16,2⟩,⟨11,5,13,7,1⟩,⟨7,13,9,17,3⟩,⟨7,3,7,3,1⟩,⟨1,10,12,6,0⟩]
  flip := false
  guide := ![⟨0,0,2,7⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,15,7,0⟩, ⟨0,7,10,0⟩, ⟨1,12,6,0⟩, ⟨0,4,0,7⟩]

theorem case287_valid : case287.Valid := by decide +kernel

def case289 : GroundedRotation (entry ⟨289, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 6, 5, 8, 7], ![false, false, false, false, true, true, false], ![true, true, false, true, true, true, true], ![0, 0, 2, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,15,0⟩,⟨0,10,15,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,11,13,16,2⟩,⟨7,13,9,17,3⟩,⟨7,8,17,12,3⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨0,0,0,0⟩, ⟨6,5,13,8⟩, ⟨0,10,4,8⟩, ⟨6,16,8,5⟩, ⟨0,8,15,4⟩]

theorem case289_valid : case289.Valid := by decide +kernel

def case290 : GroundedRotation (entry ⟨290, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 5, ![0, 2, 3, 6, 7, 8, 4], ![false, false, false, false, false, true, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,15,0⟩,⟨0,12,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,11,2⟩,⟨6,9,11,16,2⟩,⟨13,5,13,7,1⟩,⟨12,7,7,10,3⟩,⟨8,10,17,12,4⟩,⟨11,4,14,11,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,2,10⟩, ⟨0,10,4,2⟩, ⟨6,2,6,11⟩, ⟨0,0,0,0⟩, ⟨0,15,10,2⟩, ⟨6,11,16,2⟩, ⟨0,2,8,10⟩]

theorem case290_valid : case290.Valid := by decide +kernel

def case292 : GroundedRotation (entry ⟨292, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 5, ![0, 1, 2, 3, 6, 7, 8], ![false, false, false, false, false, false, true], ![false, true, true, true, true, true, true], ![0, 0, 0, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,11,16,15,0⟩,⟨0,7,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,4,14,11,1⟩,⟨6,9,11,8,2⟩,⟨11,5,13,7,1⟩,⟨7,3,7,3,1⟩,⟨8,13,9,12,4⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨0,2,8,10⟩, ⟨0,10,4,8⟩, ⟨6,11,8,6⟩, ⟨8,10,9,12⟩, ⟨0,15,10,8⟩, ⟨0,8,16,10⟩]

theorem case292_valid : case292.Valid := by decide +kernel

def case294 : GroundedRotation (entry ⟨294, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 5, ![0, 1, 2, 3, 6, 7, 8], ![false, false, false, false, false, false, true], ![false, true, true, true, true, true, true], ![0, 0, 0, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,16,0⟩,⟨0,11,16,15,0⟩,⟨0,7,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,4,14,11,1⟩,⟨9,5,5,13,1⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨0,2,8,10⟩, ⟨0,10,4,8⟩, ⟨6,11,8,6⟩, ⟨8,10,9,12⟩, ⟨0,15,10,8⟩, ⟨0,8,16,10⟩]

theorem case294_valid : case294.Valid := by decide +kernel

def case297 : GroundedRotation (entry ⟨297, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 5, ![0, 1, 2, 3, 6, 7, 8], ![false, false, false, false, false, false, true], ![false, true, true, true, true, true, true], ![0, 0, 0, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,11,16,15,0⟩,⟨0,7,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,4,14,11,1⟩,⟨12,9,11,13,5⟩,⟨11,5,13,7,1⟩,⟨7,13,9,10,3⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨0,2,8,10⟩, ⟨0,10,4,8⟩, ⟨6,11,8,6⟩, ⟨12,8,11,13⟩, ⟨0,15,10,8⟩, ⟨0,8,16,10⟩]

theorem case297_valid : case297.Valid := by decide +kernel

def case299 : GroundedRotation (entry ⟨299, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7, 8], ![false, false, false, false, false, true, false], ![true, true, true, true, false, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,13,14,17,2⟩,⟨6,9,17,13,2⟩,⟨6,11,13,8,2⟩,⟨12,7,15,16,3⟩,⟨13,4,9,11,1⟩,⟨9,5,5,13,1⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨1,12,6,0⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,13,8,6⟩, ⟨0,0,0,0⟩, ⟨6,6,14,13⟩, ⟨6,17,13,6⟩]

theorem case299_valid : case299.Valid := by decide +kernel

def case300 : GroundedRotation (entry ⟨300, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 5, ![0, 2, 3, 6, 7, 4, 8], ![false, false, false, false, false, true, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,16,0⟩,⟨0,12,16,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,14,2⟩,⟨6,13,14,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨10,9,13,16,7⟩,⟨7,11,9,12,3⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,10⟩, ⟨0,10,4,2⟩, ⟨6,2,6,11⟩, ⟨0,0,0,0⟩, ⟨6,14,11,2⟩, ⟨0,2,8,10⟩, ⟨0,16,10,2⟩]

theorem case300_valid : case300.Valid := by decide +kernel

def case302 : GroundedRotation (entry ⟨302, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 5, ![0, 2, 3, 6, 7, 4, 8], ![false, false, false, false, false, true, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,16,0⟩,⟨0,10,16,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,14,2⟩,⟨6,11,14,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,10⟩, ⟨0,10,4,2⟩, ⟨6,2,6,11⟩, ⟨0,0,0,0⟩, ⟨6,14,11,2⟩, ⟨0,2,8,10⟩, ⟨0,16,10,2⟩]

theorem case302_valid : case302.Valid := by decide +kernel

def case304 : GroundedRotation (entry ⟨304, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 5, ![0, 2, 3, 6, 7, 4, 8], ![false, false, false, false, false, true, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,16,0⟩,⟨0,12,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,13,14,11,2⟩,⟨6,9,11,13,2⟩,⟨11,7,7,15,3⟩,⟨11,5,13,7,1⟩,⟨10,4,9,17,1⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,10⟩, ⟨0,10,4,2⟩, ⟨6,2,6,11⟩, ⟨6,11,13,2⟩, ⟨6,14,11,2⟩, ⟨0,2,8,10⟩, ⟨0,16,10,2⟩]

theorem case304_valid : case304.Valid := by decide +kernel

def case305 : GroundedRotation (entry ⟨305, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 2, ![0, 3, 7, 6, 8, 4, 5], ![false, false, false, false, true, true, true], ![true, true, false, true, false, true, true], ![0, 1, 2, 2, 4, 4], ![0, 1, 4, 3, 2, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,14,2⟩,⟨6,13,14,17,2⟩,⟨6,12,17,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,10,13,8,2⟩,⟨7,9,15,7,3⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,4⟩, ⟨6,2,6,5⟩, ⟨0,0,0,0⟩, ⟨6,5,13,2⟩, ⟨0,0,0,0⟩, ⟨0,2,8,4⟩, ⟨0,10,4,2⟩]

theorem case305_valid : case305.Valid := by decide +kernel

def case306 : GroundedRotation (entry ⟨306, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 6, ![1, 3, 4, 7, 5, 8, 2], ![false, false, false, false, true, true, true], ![true, true, true, false, false, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,13,0⟩,⟨0,11,13,16,0⟩,⟨0,13,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,12,14,8,2⟩,⟨9,5,5,13,1⟩,⟨9,4,11,5,1⟩,⟨11,7,7,15,3⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,2,13⟩, ⟨1,12,6,0⟩, ⟨0,8,13,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,13,16,0⟩, ⟨0,4,0,13⟩]

theorem case306_valid : case306.Valid := by decide +kernel

def case309 : GroundedRotation (entry ⟨309, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 5, ![0, 1, 2, 3, 6, 7, 8], ![false, false, false, false, false, false, true], ![true, true, true, false, true, true, true], ![0, 0, 0, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,8,2⟩,⟨12,11,13,16,7⟩,⟨8,7,15,9,3⟩,⟨8,13,9,12,4⟩,⟨9,5,5,13,1⟩,⟨9,4,11,5,1⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,8,10,0⟩, ⟨0,2,8,10⟩, ⟨0,8,10,4⟩, ⟨0,0,0,0⟩, ⟨8,9,12,10⟩, ⟨8,15,9,10⟩, ⟨8,10,16,9⟩]

theorem case309_valid : case309.Valid := by decide +kernel

def case310 : GroundedRotation (entry ⟨310, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 7, ![0, 1, 2, 3, 5, 6, 8], ![false, false, false, false, false, false, false], ![false, true, false, true, true, true, true], ![0, 0, 0, 2, 2, 4], ![2, 1, 0, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,12,14,8,2⟩,⟨11,7,7,15,3⟩,⟨11,13,15,16,7⟩,⟨11,5,13,7,1⟩,⟨10,4,9,11,1⟩,⟨10,9,11,17,5⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨0,0,0,0⟩, ⟨6,14,8,2⟩, ⟨0,0,0,0⟩, ⟨6,6,14,8⟩, ⟨10,9,11,14⟩, ⟨10,12,9,14⟩, ⟨10,17,14,9⟩]

theorem case310_valid : case310.Valid := by decide +kernel

def case311 : GroundedRotation (entry ⟨311, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 7, 5, 8, 6], ![false, false, false, false, true, true, false], ![true, true, false, true, true, true, true], ![0, 0, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,11,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,8,2⟩,⟨11,7,7,15,3⟩,⟨11,5,13,7,1⟩,⟨8,13,9,12,4⟩,⟨10,4,17,11,1⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨0,0,0,0⟩, ⟨8,15,9,4⟩, ⟨0,10,4,8⟩, ⟨0,8,16,4⟩, ⟨8,9,12,4⟩]

theorem case311_valid : case311.Valid := by decide +kernel

def case313 : GroundedRotation (entry ⟨313, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨5, 8, ![0, 1, 2, 3, 4, 6, 7], ![false, false, false, false, false, false, false], ![true, true, true, true, true, true, true], ![0, 0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,16,0⟩,⟨0,11,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨9,5,5,13,1⟩,⟨9,4,11,5,1⟩,⟨11,7,7,15,3⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨0,16,10,0⟩, ⟨0,16,10,2⟩, ⟨0,16,10,4⟩, ⟨10,17,11,6⟩, ⟨0,8,16,10⟩, ⟨8,17,12,10⟩, ⟨8,10,15,17⟩]

theorem case313_valid : case313.Valid := by decide +kernel

def case315 : GroundedRotation (entry ⟨315, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 6, ![1, 3, 4, 7, 8, 5, 2], ![false, false, false, false, false, true, true], ![true, true, true, true, false, false, true], ![0, 0, 1, 2, 2, 5], ![0, 1, 2, 3, 5, 4, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,13,0⟩,⟨0,11,13,15,0⟩,⟨0,7,15,17,0⟩,⟨0,13,17,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,4,14,16,1⟩,⟨6,12,16,8,2⟩,⟨9,5,5,13,1⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,13⟩, ⟨1,12,6,0⟩, ⟨0,8,13,0⟩, ⟨0,13,15,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,13⟩]

theorem case315_valid : case315.Valid := by decide +kernel

def case317 : GroundedRotation (entry ⟨317, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 3, ![0, 2, 5, 6, 7, 8, 4], ![false, false, false, false, true, true, true], ![true, false, false, true, true, true, true], ![0, 1, 1, 2, 2, 3], ![0, 2, 1, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,13,0⟩,⟨0,5,13,7,0⟩,⟨0,7,7,15,0⟩,⟨0,10,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,4,6,14,1⟩,⟨6,11,14,16,2⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨0,0,2,7⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,13,7,2⟩, ⟨0,7,15,2⟩, ⟨6,2,6,16⟩, ⟨0,2,8,7⟩]

theorem case317_valid : case317.Valid := by decide +kernel

def case319 : GroundedRotation (entry ⟨319, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 7, ![0, 1, 2, 3, 5, 6, 8], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 0, 2, 2, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,15,0⟩,⟨0,7,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,4,14,11,1⟩,⟨6,9,11,16,2⟩,⟨6,12,16,8,2⟩,⟨11,5,13,7,1⟩,⟨7,13,9,17,3⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨0,8,15,0⟩, ⟨0,2,8,15⟩, ⟨0,8,15,4⟩, ⟨6,6,14,8⟩, ⟨0,8,15,10⟩, ⟨10,12,9,14⟩, ⟨6,16,8,14⟩]

theorem case319_valid : case319.Valid := by decide +kernel

def case321 : GroundedRotation (entry ⟨321, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 4, ![0, 1, 2, 5, 6, 7, 8], ![false, false, false, false, false, true, true], ![false, true, false, true, true, true, true], ![0, 0, 2, 2, 3, 4], ![2, 1, 0, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,16,2⟩,⟨6,12,16,8,2⟩,⟨11,7,7,15,3⟩,⟨11,5,13,7,1⟩,⟨8,13,17,12,4⟩,⟨10,4,9,11,1⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨6,2,6,8⟩, ⟨0,0,0,0⟩, ⟨10,9,11,6⟩, ⟨10,6,12,9⟩, ⟨6,6,14,8⟩, ⟨6,16,8,6⟩]

theorem case321_valid : case321.Valid := by decide +kernel

def case322 : GroundedRotation (entry ⟨322, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 2, ![0, 3, 6, 8, 4, 7, 5], ![false, false, false, true, true, false, true], ![true, true, true, false, true, false, true], ![0, 1, 2, 3, 3, 4], ![0, 1, 2, 5, 4, 3, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,14,2⟩,⟨6,12,14,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,9,13,16,2⟩,⟨6,11,16,8,2⟩,⟨7,13,9,17,3⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,4⟩, ⟨6,2,6,5⟩, ⟨6,5,13,2⟩, ⟨0,0,0,0⟩, ⟨0,2,8,4⟩, ⟨0,0,0,0⟩, ⟨0,10,4,2⟩]

theorem case322_valid : case322.Valid := by decide +kernel

def case324 : GroundedRotation (entry ⟨324, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨7, 8, ![0, 1, 2, 3, 4, 5, 6], ![false, false, false, false, false, false, false], ![false, true, true, true, true, true, true], ![0, 0, 0, 1, 2, 2], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,9,14,16,2⟩,⟨11,7,7,15,3⟩,⟨11,5,13,7,1⟩,⟨10,4,9,11,1⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨6,14,16,2⟩, ⟨8,15,17,4⟩, ⟨6,6,14,16⟩, ⟨6,14,16,8⟩, ⟨8,10,15,17⟩, ⟨8,15,17,12⟩]

theorem case324_valid : case324.Valid := by decide +kernel

def case325 : GroundedRotation (entry ⟨325, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 2, ![0, 3, 6, 7, 8, 5, 4], ![false, false, false, false, true, true, true], ![true, true, true, false, false, true, true], ![0, 1, 1, 2, 3, 4], ![0, 1, 2, 4, 3, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,14,2⟩,⟨6,11,14,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,9,13,16,2⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,4⟩, ⟨6,2,6,5⟩, ⟨6,5,13,2⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,10,4,2⟩, ⟨0,2,8,4⟩]

theorem case325_valid : case325.Valid := by decide +kernel

def case327 : GroundedRotation (entry ⟨327, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 4, ![0, 1, 2, 5, 6, 7, 8], ![false, false, false, false, false, true, true], ![false, true, false, true, true, true, true], ![0, 0, 2, 2, 3, 4], ![2, 1, 0, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,13,14,16,2⟩,⟨11,7,7,15,3⟩,⟨11,12,15,10,7⟩,⟨11,5,13,7,1⟩,⟨10,4,9,11,1⟩,⟨13,9,11,13,5⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨6,2,6,8⟩, ⟨0,0,0,0⟩, ⟨10,9,11,6⟩, ⟨10,6,12,9⟩, ⟨6,6,14,8⟩, ⟨6,16,8,6⟩]

theorem case327_valid : case327.Valid := by decide +kernel

def case328 : GroundedRotation (entry ⟨328, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 5, ![0, 2, 3, 6, 7, 8, 4], ![false, false, false, false, false, true, true], ![true, true, true, true, true, false, true], ![0, 0, 1, 2, 3, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,13,14,11,2⟩,⟨6,9,11,13,2⟩,⟨6,11,13,16,2⟩,⟨12,7,15,10,3⟩,⟨13,4,9,11,1⟩,⟨9,5,5,13,1⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,10⟩, ⟨0,10,4,2⟩, ⟨6,2,6,11⟩, ⟨6,11,13,2⟩, ⟨6,14,11,2⟩, ⟨0,0,0,0⟩, ⟨0,2,8,10⟩]

theorem case328_valid : case328.Valid := by decide +kernel

def case334 : GroundedRotation (entry ⟨334, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 5, ![0, 1, 2, 3, 6, 8, 7], ![false, false, false, false, false, false, false], ![false, true, true, true, true, true, true], ![0, 0, 0, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,15,0⟩,⟨0,13,15,17,0⟩,⟨0,7,17,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,4,16,11,1⟩,⟨9,5,5,13,1⟩,⟨9,12,13,15,5⟩,⟨7,3,7,3,1⟩,⟨8,10,14,12,4⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨0,2,8,10⟩, ⟨0,10,4,8⟩, ⟨6,11,8,6⟩, ⟨8,10,9,12⟩, ⟨0,17,10,8⟩, ⟨0,8,15,10⟩]

theorem case334_valid : case334.Valid := by decide +kernel

def case337 : GroundedRotation (entry ⟨337, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 2, ![0, 3, 6, 7, 8, 4, 5], ![false, false, false, false, false, true, true], ![true, true, true, false, false, true, true], ![0, 1, 1, 1, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,16,2⟩,⟨6,13,16,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,10,13,15,2⟩,⟨6,11,15,8,2⟩,⟨7,8,14,12,3⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,4⟩, ⟨6,2,6,5⟩, ⟨6,5,13,2⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,2,8,4⟩, ⟨0,10,4,2⟩]

theorem case337_valid : case337.Valid := by decide +kernel

def case341 : GroundedRotation (entry ⟨341, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 2, ![0, 3, 6, 8, 7, 5, 4], ![false, false, false, false, false, true, true], ![true, true, true, false, false, true, true], ![0, 1, 1, 2, 3, 4], ![0, 1, 2, 4, 3, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,16,2⟩,⟨6,13,16,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,10,13,15,2⟩,⟨12,11,15,17,7⟩,⟨7,8,14,12,3⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨0,0,2,4⟩, ⟨6,2,6,5⟩, ⟨6,5,13,2⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,10,4,2⟩, ⟨0,2,8,4⟩]

theorem case341_valid : case341.Valid := by decide +kernel

def case344 : GroundedRotation (entry ⟨344, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 6, 7, 8, 5], ![false, false, false, false, false, false, true], ![true, true, false, true, true, true, true], ![0, 0, 2, 2, 2, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,15,0⟩,⟨0,13,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,9,16,8,2⟩,⟨12,5,13,7,1⟩,⟨13,7,7,17,3⟩,⟨8,10,9,12,4⟩,⟨11,4,14,11,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨0,0,0,0⟩, ⟨8,9,12,4⟩, ⟨0,8,15,4⟩, ⟨8,17,9,4⟩, ⟨0,10,4,8⟩]

theorem case344_valid : case344.Valid := by decide +kernel

def case353 : GroundedRotation (entry ⟨353, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,13,2⟩,⟨6,5,13,16,1⟩,⟨12,11,15,10,7⟩,⟨8,7,7,12,3⟩,⟨1,13,17,14,0⟩,⟨1,10,14,6,0⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,6,13,8⟩, ⟨8,10,7,12⟩, ⟨1,12,17,6⟩, ⟨1,14,6,12⟩]

theorem case353_valid : case353.Valid := by decide +kernel

def case356 : GroundedRotation (entry ⟨356, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, true, true, false, true], ![0, 0, 1, 2, 3, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,16,0⟩,⟨0,9,16,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,10,13,8,2⟩,⟨7,12,9,12,3⟩,⟨7,3,7,3,1⟩,⟨8,13,14,17,6⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,13,8,6⟩, ⟨6,6,11,13⟩, ⟨0,0,0,0⟩, ⟨1,12,14,6⟩]

theorem case356_valid : case356.Valid := by decide +kernel

def case358 : GroundedRotation (entry ⟨358, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,16,0⟩,⟨0,5,16,15,0⟩,⟨0,9,15,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,11,2⟩,⟨6,4,11,5,1⟩,⟨5,3,1,7,3⟩,⟨7,11,9,12,3⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,13,8,6⟩, ⟨6,6,11,13⟩, ⟨1,12,17,6⟩, ⟨1,14,6,12⟩]

theorem case358_valid : case358.Valid := by decide +kernel

def case359 : GroundedRotation (entry ⟨359, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,5,16,15,0⟩,⟨0,11,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,11,2⟩,⟨6,9,11,13,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨11,7,7,10,3⟩,⟨1,13,12,17,0⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,13,8,6⟩, ⟨6,6,11,13⟩, ⟨1,12,17,6⟩, ⟨1,14,6,12⟩]

theorem case359_valid : case359.Valid := by decide +kernel

def case361 : GroundedRotation (entry ⟨361, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, true, true, false, true], ![0, 0, 1, 2, 3, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,16,0⟩,⟨0,9,16,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨7,11,9,12,3⟩,⟨7,3,7,3,1⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,13,8,6⟩, ⟨6,6,11,13⟩, ⟨0,0,0,0⟩, ⟨1,12,14,6⟩]

theorem case361_valid : case361.Valid := by decide +kernel

def case362 : GroundedRotation (entry ⟨362, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 5, ![0, 2, 3, 6, 7, 4, 8], ![false, false, false, false, false, true, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,11,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,11,2⟩,⟨6,9,11,13,2⟩,⟨12,5,13,15,1⟩,⟨11,7,7,10,3⟩,⟨1,13,12,14,0⟩,⟨10,4,17,11,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,2,10⟩, ⟨0,10,4,2⟩, ⟨6,2,6,11⟩, ⟨6,11,13,2⟩, ⟨0,0,0,0⟩, ⟨0,2,8,10⟩, ⟨0,16,10,2⟩]

theorem case362_valid : case362.Valid := by decide +kernel

def case366 : GroundedRotation (entry ⟨366, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 7, ![0, 1, 2, 4, 5, 6, 8], ![false, false, false, false, false, false, false], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,16,0⟩,⟨0,11,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,11,2⟩,⟨6,9,11,13,2⟩,⟨6,5,13,15,1⟩,⟨11,7,7,10,3⟩,⟨10,13,14,17,6⟩,⟨10,4,17,11,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,14,6,0⟩, ⟨6,2,6,15⟩, ⟨1,14,6,4⟩, ⟨6,15,8,6⟩, ⟨6,6,11,15⟩, ⟨1,12,14,6⟩, ⟨10,6,14,17⟩]

theorem case366_valid : case366.Valid := by decide +kernel

def case370 : GroundedRotation (entry ⟨370, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 3, ![1, 4, 8, 7, 5, 6, 2], ![false, false, false, true, true, true, true], ![true, false, false, true, true, true, true], ![0, 1, 1, 2, 2, 4], ![0, 2, 1, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,15,0⟩,⟨0,5,15,7,0⟩,⟨0,7,7,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,4,6,11,1⟩,⟨6,9,11,16,2⟩,⟨5,3,1,7,3⟩,⟨7,11,9,17,3⟩]
  flip := false
  guide := ![⟨0,0,2,7⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,15,7,0⟩, ⟨0,7,10,0⟩, ⟨1,6,0,12⟩, ⟨0,4,0,7⟩]

theorem case370_valid : case370.Valid := by decide +kernel

def case371 : GroundedRotation (entry ⟨371, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 3, ![1, 4, 8, 7, 5, 6, 2], ![false, false, false, true, true, true, true], ![true, false, false, true, true, true, true], ![0, 1, 1, 2, 2, 4], ![0, 2, 1, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,15,0⟩,⟨0,5,15,7,0⟩,⟨0,7,7,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,4,6,11,1⟩,⟨6,9,11,16,2⟩,⟨10,13,16,15,8⟩,⟨5,3,1,7,3⟩,⟨7,11,9,17,3⟩,⟨8,12,17,12,4⟩]
  flip := false
  guide := ![⟨0,0,2,7⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,15,7,0⟩, ⟨0,7,10,0⟩, ⟨1,6,0,12⟩, ⟨0,4,0,7⟩]

theorem case371_valid : case371.Valid := by decide +kernel

def case375 : GroundedRotation (entry ⟨375, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7, 8], ![false, false, false, false, false, true, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,15,0⟩,⟨0,12,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,9,16,13,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨12,13,7,10,15⟩,⟨8,7,17,12,3⟩,⟨1,11,14,6,0⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨1,12,9,6⟩, ⟨0,0,0,0⟩, ⟨1,14,6,12⟩, ⟨6,6,16,13⟩]

theorem case375_valid : case375.Valid := by decide +kernel

def case380 : GroundedRotation (entry ⟨380, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 7, 5, 8, 6], ![false, false, false, false, true, false, false], ![true, true, false, true, true, true, true], ![0, 0, 2, 2, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,15,0⟩,⟨0,5,15,7,0⟩,⟨0,11,7,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,9,16,8,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨11,7,7,17,3⟩,⟨8,13,9,12,4⟩]
  flip := true
  guide := ![⟨0,4,0,8⟩, ⟨0,2,8,4⟩, ⟨0,0,0,0⟩, ⟨0,8,15,4⟩, ⟨0,10,4,8⟩, ⟨8,17,9,4⟩, ⟨8,9,12,4⟩]

theorem case380_valid : case380.Valid := by decide +kernel

def case382 : GroundedRotation (entry ⟨382, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, false, true, true, true, true, true], ![0, 0, 1, 2, 3, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,15,0⟩,⟨0,11,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,16,2⟩,⟨6,12,16,8,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,7,7,17,3⟩,⟨8,13,17,12,4⟩,⟨1,10,14,6,0⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨0,0,0,0⟩, ⟨1,4,12,6⟩, ⟨1,12,9,6⟩, ⟨8,10,7,12⟩, ⟨8,7,17,12⟩, ⟨1,14,6,12⟩]

theorem case382_valid : case382.Valid := by decide +kernel

def case390 : GroundedRotation (entry ⟨390, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 3, ![0, 1, 4, 8, 7, 5, 6], ![false, false, false, false, true, false, true], ![true, false, false, true, true, true, true], ![0, 1, 2, 2, 2, 3], ![0, 2, 1, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,16,2⟩,⟨6,12,16,8,2⟩,⟨11,5,15,7,1⟩,⟨8,7,7,17,3⟩,⟨8,13,17,12,4⟩,⟨1,10,14,6,0⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨1,0,4,6⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨8,7,17,4⟩, ⟨1,14,6,4⟩, ⟨8,4,10,7⟩, ⟨1,4,12,6⟩]

theorem case390_valid : case390.Valid := by decide +kernel

def case393 : GroundedRotation (entry ⟨393, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 3, 7, 8, 5, 6, 2], ![false, false, false, true, true, true, true], ![true, true, true, false, true, true, true], ![0, 1, 2, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,13,2⟩,⟨6,5,13,8,1⟩,⟨12,11,15,16,7⟩,⟨1,7,12,9,0⟩,⟨1,13,9,14,0⟩,⟨10,9,17,13,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨0,0,2,8⟩, ⟨1,6,0,9⟩, ⟨1,9,14,0⟩, ⟨0,0,0,0⟩, ⟨0,8,10,0⟩, ⟨1,12,9,0⟩, ⟨0,4,0,8⟩]

theorem case393_valid : case393.Valid := by decide +kernel

def case394 : GroundedRotation (entry ⟨394, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,13,2⟩,⟨6,10,13,8,2⟩,⟨11,5,16,15,1⟩,⟨8,7,7,12,3⟩,⟨1,13,12,17,0⟩,⟨1,12,17,14,0⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,6,13,8⟩, ⟨8,7,12,10⟩, ⟨1,12,17,6⟩, ⟨1,14,6,12⟩]

theorem case394_valid : case394.Valid := by decide +kernel

def case396 : GroundedRotation (entry ⟨396, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,13,2⟩,⟨6,5,13,16,1⟩,⟨6,11,16,8,2⟩,⟨8,7,7,12,3⟩,⟨1,13,17,14,0⟩,⟨9,12,14,11,5⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,6,13,8⟩, ⟨8,7,12,10⟩, ⟨1,12,17,6⟩, ⟨1,14,6,12⟩]

theorem case396_valid : case396.Valid := by decide +kernel

def case399 : GroundedRotation (entry ⟨399, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,13,2⟩,⟨6,5,13,16,1⟩,⟨8,7,7,12,3⟩,⟨1,11,17,14,0⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,6,13,8⟩, ⟨8,7,12,10⟩, ⟨1,12,17,6⟩, ⟨1,14,6,12⟩]

theorem case399_valid : case399.Valid := by decide +kernel

def case400 : GroundedRotation (entry ⟨400, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,13,2⟩,⟨6,5,13,16,1⟩,⟨12,11,15,10,7⟩,⟨1,7,12,17,0⟩,⟨1,13,17,14,0⟩,⟨10,9,11,13,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨6,6,13,8⟩, ⟨10,11,13,6⟩, ⟨1,12,17,6⟩, ⟨1,14,6,12⟩]

theorem case400_valid : case400.Valid := by decide +kernel

def case413 : GroundedRotation (entry ⟨413, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 6, ![1, 3, 4, 7, 8, 5, 2], ![false, false, false, false, false, true, true], ![true, true, true, true, false, false, true], ![0, 0, 1, 1, 2, 5], ![0, 1, 2, 3, 5, 4, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,13,0⟩,⟨0,5,13,15,0⟩,⟨0,11,15,17,0⟩,⟨0,7,17,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,4,16,11,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,2,13⟩, ⟨1,6,0,12⟩, ⟨0,8,13,0⟩, ⟨0,13,15,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,13⟩]

theorem case413_valid : case413.Valid := by decide +kernel

def case414 : GroundedRotation (entry ⟨414, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 7, ![1, 3, 4, 8, 5, 6, 2], ![false, false, false, false, true, true, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 2, 2, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,15,0⟩,⟨0,11,15,17,0⟩,⟨0,7,17,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,4,16,11,1⟩,⟨6,9,11,8,2⟩,⟨12,5,13,15,1⟩,⟨7,3,7,3,1⟩,⟨8,13,9,12,4⟩]
  flip := false
  guide := ![⟨0,0,2,15⟩, ⟨1,14,6,0⟩, ⟨0,8,15,0⟩, ⟨0,15,17,0⟩, ⟨0,0,0,0⟩, ⟨1,12,14,0⟩, ⟨0,4,0,15⟩]

theorem case414_valid : case414.Valid := by decide +kernel

def case418 : GroundedRotation (entry ⟨418, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 3, 8, 7, 6, 5, 2], ![false, false, false, false, true, true, true], ![true, true, false, true, true, true, true], ![0, 1, 2, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,9,16,13,2⟩,⟨6,5,13,8,1⟩,⟨8,11,15,17,4⟩,⟨8,7,17,12,3⟩,⟨1,13,9,14,0⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨0,0,2,8⟩, ⟨1,6,0,9⟩, ⟨0,0,0,0⟩, ⟨1,9,14,0⟩, ⟨1,12,9,0⟩, ⟨0,8,10,0⟩, ⟨0,4,0,8⟩]

theorem case418_valid : case418.Valid := by decide +kernel

def case422 : GroundedRotation (entry ⟨422, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 3, ![0, 1, 4, 6, 5, 7, 8], ![false, false, false, true, false, true, true], ![true, true, false, true, true, true, true], ![0, 1, 2, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,16,2⟩,⟨6,12,16,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,10,13,8,2⟩,⟨11,9,15,17,7⟩,⟨7,13,9,12,3⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨1,0,4,6⟩, ⟨6,2,6,5⟩, ⟨0,0,0,0⟩, ⟨1,4,12,6⟩, ⟨6,11,5,6⟩, ⟨1,14,6,4⟩, ⟨6,6,16,5⟩]

theorem case422_valid : case422.Valid := by decide +kernel

def case425 : GroundedRotation (entry ⟨425, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 3, ![0, 1, 4, 6, 5, 7, 8], ![false, false, false, true, false, true, true], ![true, true, false, true, true, true, true], ![0, 1, 2, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,16,2⟩,⟨6,12,16,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,10,13,8,2⟩,⟨7,13,9,12,3⟩,⟨7,9,17,7,3⟩,⟨7,3,7,3,1⟩]
  flip := false
  guide := ![⟨1,0,4,6⟩, ⟨6,2,6,5⟩, ⟨0,0,0,0⟩, ⟨1,4,12,6⟩, ⟨6,11,5,6⟩, ⟨1,14,6,4⟩, ⟨6,6,16,5⟩]

theorem case425_valid : case425.Valid := by decide +kernel

def case426 : GroundedRotation (entry ⟨426, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 7, 8, 6], ![false, false, false, false, false, false, true], ![true, true, false, true, true, true, true], ![0, 0, 1, 2, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,9,16,13,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,15,1⟩,⟨5,4,5,1,3⟩,⟨8,7,17,12,3⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨0,0,0,0⟩, ⟨0,8,10,4⟩, ⟨1,11,14,4⟩, ⟨8,4,10,17⟩, ⟨1,4,12,11⟩]

theorem case426_valid : case426.Valid := by decide +kernel

def case428 : GroundedRotation (entry ⟨428, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 7, ![0, 1, 2, 4, 5, 6, 8], ![false, false, false, false, false, false, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 2, 2, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,9,16,13,2⟩,⟨6,5,13,15,1⟩,⟨6,11,15,8,2⟩,⟨8,7,17,12,3⟩,⟨10,13,9,16,6⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := true
  guide := ![⟨1,14,6,0⟩, ⟨6,2,6,15⟩, ⟨1,14,6,4⟩, ⟨6,15,8,6⟩, ⟨0,0,0,0⟩, ⟨1,12,14,6⟩, ⟨6,6,16,15⟩]

theorem case428_valid : case428.Valid := by decide +kernel

def case432 : GroundedRotation (entry ⟨432, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 6, ![1, 3, 4, 7, 5, 8, 2], ![false, false, false, false, true, false, true], ![true, true, true, true, false, false, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 5, 4, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,9,8,13,0⟩,⟨0,5,13,15,0⟩,⟨0,11,15,17,0⟩,⟨0,13,17,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,12,16,8,2⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩,⟨11,7,7,17,3⟩]
  flip := false
  guide := ![⟨0,0,2,13⟩, ⟨1,6,0,12⟩, ⟨0,8,13,0⟩, ⟨0,13,15,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,13⟩]

theorem case432_valid : case432.Valid := by decide +kernel

def case435 : GroundedRotation (entry ⟨435, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 7, ![1, 3, 4, 8, 6, 5, 2], ![false, false, false, false, true, true, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,15,0⟩,⟨0,11,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,9,16,8,2⟩,⟨12,5,13,15,1⟩,⟨11,7,7,17,3⟩,⟨8,13,9,12,4⟩,⟨10,4,14,11,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,2,15⟩, ⟨1,14,6,0⟩, ⟨0,8,15,0⟩, ⟨0,0,0,0⟩, ⟨1,12,14,0⟩, ⟨0,15,10,0⟩, ⟨0,4,0,15⟩]

theorem case435_valid : case435.Valid := by decide +kernel

def case436 : GroundedRotation (entry ⟨436, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 3, 7, 5, 2, 8, 6], ![false, false, false, true, true, false, true], ![true, true, true, false, true, false, true], ![0, 1, 2, 3, 3, 4], ![0, 1, 2, 5, 4, 3, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,15,0⟩,⟨0,11,15,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,12,16,8,2⟩,⟨5,3,1,7,3⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨11,7,7,17,3⟩,⟨8,13,17,12,4⟩]
  flip := true
  guide := ![⟨0,0,2,8⟩, ⟨1,6,0,9⟩, ⟨0,8,15,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,8⟩, ⟨0,0,0,0⟩, ⟨1,12,9,0⟩]

theorem case436_valid : case436.Valid := by decide +kernel

def case442 : GroundedRotation (entry ⟨442, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 5, ![0, 1, 3, 4, 7, 6, 8], ![false, false, false, false, false, true, false], ![true, true, false, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,12,16,8,2⟩,⟨5,3,1,7,3⟩,⟨5,11,7,15,1⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨8,13,17,12,4⟩,⟨3,7,3,7,1⟩]
  flip := true
  guide := ![⟨0,10,4,0⟩, ⟨0,10,4,2⟩, ⟨0,0,0,0⟩, ⟨0,8,10,4⟩, ⟨1,11,14,4⟩, ⟨1,4,12,11⟩, ⟨8,4,10,17⟩]

theorem case442_valid : case442.Valid := by decide +kernel

def case444 : GroundedRotation (entry ⟨444, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 3, 8, 6, 2, 7, 5], ![false, false, false, true, true, false, true], ![true, true, true, false, true, true, true], ![0, 1, 2, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,5,16,8,1⟩,⟨8,11,15,12,4⟩,⟨1,7,17,9,0⟩,⟨1,13,9,14,0⟩,⟨10,9,14,13,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨0,0,2,8⟩, ⟨1,6,0,9⟩, ⟨1,17,9,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,8⟩, ⟨1,9,14,0⟩, ⟨0,8,10,0⟩]

theorem case444_valid : case444.Valid := by decide +kernel

def case445 : GroundedRotation (entry ⟨445, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨6, 7, ![0, 1, 2, 3, 4, 5, 8], ![false, false, false, false, false, false, false], ![true, false, true, true, true, true, true], ![0, 0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,16,2⟩,⟨6,11,16,8,2⟩,⟨8,5,15,7,1⟩,⟨8,7,7,17,3⟩,⟨8,13,17,12,4⟩,⟨9,12,14,11,5⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨1,12,14,0⟩, ⟨0,0,0,0⟩, ⟨1,4,12,14⟩, ⟨1,12,14,6⟩, ⟨11,13,15,8⟩, ⟨8,10,15,12⟩, ⟨8,17,12,15⟩]

theorem case445_valid : case445.Valid := by decide +kernel

def case546 : GroundedRotation (entry ⟨546, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 4, ![0, 2, 3, 6, 7, 8, 5], ![false, false, false, false, false, true, true], ![true, true, true, false, true, false, true], ![0, 0, 1, 2, 3, 5], ![0, 1, 2, 5, 4, 3, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,11,10,16,0⟩,⟨0,13,16,15,0⟩,⟨0,8,15,9,0⟩,⟨0,10,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨11,5,5,13,1⟩,⟨11,4,8,5,1⟩,⟨8,9,3,9,7⟩,⟨8,3,7,3,1⟩,⟨10,12,17,12,4⟩]
  flip := true
  guide := ![⟨0,0,2,9⟩, ⟨0,9,4,2⟩, ⟨6,2,6,8⟩, ⟨0,0,0,0⟩, ⟨0,15,9,2⟩, ⟨0,0,0,0⟩, ⟨0,2,10,9⟩]

theorem case546_valid : case546.Valid := by decide +kernel

def case548 : GroundedRotation (entry ⟨548, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 4, ![0, 2, 3, 6, 7, 8, 5], ![false, false, false, false, false, true, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,13,10,15,0⟩,⟨0,8,15,9,0⟩,⟨0,10,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,16,2⟩,⟨13,5,13,7,1⟩,⟨8,9,3,9,7⟩,⟨8,3,7,3,1⟩,⟨10,12,17,12,4⟩,⟨6,4,14,8,1⟩]
  flip := true
  guide := ![⟨0,0,2,9⟩, ⟨0,9,4,2⟩, ⟨6,2,6,8⟩, ⟨0,0,0,0⟩, ⟨0,15,9,2⟩, ⟨7,2,8,16⟩, ⟨0,2,10,9⟩]

theorem case548_valid : case548.Valid := by decide +kernel

def case552 : GroundedRotation (entry ⟨552, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 4, ![0, 2, 3, 6, 7, 5, 8], ![false, false, false, false, false, true, false], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,12,10,17,0⟩,⟨0,8,17,9,0⟩,⟨0,9,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,4,8,5,1⟩,⟨7,5,5,13,1⟩,⟨12,11,13,15,7⟩,⟨8,3,7,3,1⟩,⟨9,13,11,12,3⟩,⟨1,10,12,6,0⟩]
  flip := true
  guide := ![⟨0,0,2,9⟩, ⟨0,9,4,2⟩, ⟨6,2,6,8⟩, ⟨7,2,8,13⟩, ⟨6,8,2,14⟩, ⟨0,2,10,9⟩, ⟨0,17,9,2⟩]

theorem case552_valid : case552.Valid := by decide +kernel

def case580 : GroundedRotation (entry ⟨580, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 4, ![0, 2, 3, 6, 7, 5, 8], ![false, false, false, false, false, true, false], ![true, true, true, true, false, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,12,10,17,0⟩,⟨0,8,17,9,0⟩,⟨0,9,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,4,8,5,1⟩,⟨7,5,5,13,1⟩,⟨12,11,15,17,7⟩,⟨8,3,7,3,1⟩,⟨9,13,11,12,3⟩,⟨1,10,14,6,0⟩]
  flip := true
  guide := ![⟨0,0,2,9⟩, ⟨0,9,4,2⟩, ⟨6,2,6,8⟩, ⟨7,2,8,13⟩, ⟨0,0,0,0⟩, ⟨0,2,10,9⟩, ⟨0,17,9,2⟩]

theorem case580_valid : case580.Valid := by decide +kernel

def case610 : GroundedRotation (entry ⟨610, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 4, ![0, 1, 2, 5, 8, 6, 7], ![false, false, false, false, false, true, true], ![true, true, true, false, false, true, true], ![0, 0, 1, 3, 4, 4], ![0, 1, 2, 4, 3, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,5,8,13,1⟩,⟨7,13,13,16,2⟩,⟨10,8,15,9,3⟩,⟨1,9,9,12,0⟩,⟨1,12,12,6,0⟩,⟨6,11,14,8,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := false
  guide := ![⟨1,6,0,9⟩, ⟨6,2,6,8⟩, ⟨1,4,9,6⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨1,9,12,6⟩, ⟨6,6,14,8⟩]

theorem case610_valid : case610.Valid := by decide +kernel

def case637 : GroundedRotation (entry ⟨637, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,4), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 8, 7], ![false, false, false, false, false, false, true], ![true, false, true, true, true, true, true], ![0, 0, 1, 1, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,12,8,16,2⟩,⟨7,5,16,15,1⟩,⟨10,13,7,12,4⟩,⟨1,9,17,14,0⟩,⟨1,11,14,6,0⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨13,8,7,9,3⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨0,0,0,0⟩, ⟨1,4,12,6⟩, ⟨12,6,13,8⟩, ⟨10,7,12,10⟩, ⟨1,12,17,6⟩, ⟨1,14,6,12⟩]

theorem case637_valid : case637.Valid := by decide +kernel

def case652 : GroundedRotation (entry ⟨652, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,4), by decide⟩, by decide +kernel⟩]
  ground := ⟨5, 8, ![0, 1, 2, 3, 4, 6, 7], ![false, false, false, false, false, false, false], ![false, true, true, true, true, true, true], ![0, 0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,12,8,16,2⟩,⟨7,11,16,13,2⟩,⟨7,5,13,15,1⟩,⟨7,13,15,10,2⟩,⟨10,9,17,12,3⟩,⟨11,4,11,5,1⟩,⟨5,3,1,7,3⟩,⟨13,8,7,9,3⟩]
  flip := true
  guide := ![⟨0,0,0,0⟩, ⟨7,10,2,16⟩, ⟨10,4,10,17⟩, ⟨12,11,16,6⟩, ⟨7,8,16,10⟩, ⟨7,16,13,10⟩, ⟨7,15,10,16⟩]

theorem case652_valid : case652.Valid := by decide +kernel

def case653 : GroundedRotation (entry ⟨653, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,4), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 5, ![1, 4, 3, 8, 7, 6, 2], ![false, false, false, false, false, true, true], ![true, false, true, true, true, false, true], ![0, 1, 1, 2, 3, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,12,8,16,2⟩,⟨7,5,16,10,1⟩,⟨10,13,15,12,4⟩,⟨1,9,17,11,0⟩,⟨1,11,11,14,0⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨13,8,7,9,3⟩]
  flip := true
  guide := ![⟨0,0,2,10⟩, ⟨0,0,0,0⟩, ⟨1,6,0,11⟩, ⟨1,17,11,0⟩, ⟨1,11,14,0⟩, ⟨0,0,0,0⟩, ⟨0,10,4,0⟩]

theorem case653_valid : case653.Valid := by decide +kernel

def case661 : GroundedRotation (entry ⟨661, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7, 8], ![false, false, false, false, false, true, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,5,8,15,1⟩,⟨7,13,15,10,2⟩,⟨10,8,17,12,3⟩,⟨1,9,9,14,0⟩,⟨1,12,14,6,0⟩,⟨6,11,16,13,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨1,12,9,6⟩, ⟨0,0,0,0⟩, ⟨1,14,6,12⟩, ⟨6,6,16,13⟩]

theorem case661_valid : case661.Valid := by decide +kernel

def case666 : GroundedRotation (entry ⟨666, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 7, ![0, 1, 3, 4, 5, 8, 6], ![false, false, false, false, false, false, true], ![true, false, true, true, true, true, true], ![0, 0, 1, 1, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,5,8,15,1⟩,⟨10,13,15,17,4⟩,⟨10,8,17,12,3⟩,⟨1,9,9,14,0⟩,⟨1,12,14,6,0⟩,⟨6,11,16,13,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := false
  guide := ![⟨1,0,4,14⟩, ⟨0,0,0,0⟩, ⟨1,14,6,4⟩, ⟨1,9,14,4⟩, ⟨10,4,10,15⟩, ⟨10,15,17,4⟩, ⟨1,4,12,14⟩]

theorem case666_valid : case666.Valid := by decide +kernel

def case668 : GroundedRotation (entry ⟨668, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 6, ![0, 1, 2, 4, 5, 7, 8], ![false, false, false, false, false, true, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 1, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,5,8,15,1⟩,⟨7,13,15,17,2⟩,⟨10,8,17,12,3⟩,⟨1,9,9,14,0⟩,⟨1,12,14,6,0⟩,⟨6,11,16,13,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨1,6,0,12⟩, ⟨6,2,6,13⟩, ⟨1,4,12,6⟩, ⟨1,12,9,6⟩, ⟨0,0,0,0⟩, ⟨1,14,6,12⟩, ⟨6,6,16,13⟩]

theorem case668_valid : case668.Valid := by decide +kernel

def case679 : GroundedRotation (entry ⟨679, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 3, ![0, 1, 4, 5, 6, 8, 7], ![false, false, false, false, true, true, true], ![true, true, false, true, true, true, true], ![0, 1, 1, 2, 2, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,12,8,17,2⟩,⟨8,9,3,9,4⟩,⟨8,13,9,12,3⟩,⟨8,11,17,7,3⟩,⟨8,3,7,3,1⟩,⟨1,10,14,6,0⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩]
  flip := false
  guide := ![⟨1,0,4,6⟩, ⟨6,2,6,5⟩, ⟨0,0,0,0⟩, ⟨6,11,5,6⟩, ⟨1,4,12,6⟩, ⟨6,6,16,5⟩, ⟨1,14,6,4⟩]

theorem case679_valid : case679.Valid := by decide +kernel

def case682 : GroundedRotation (entry ⟨682, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 7, ![0, 1, 2, 4, 5, 6, 8], ![false, false, false, false, false, false, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 1, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,17,2⟩,⟨10,8,17,12,3⟩,⟨1,12,14,6,0⟩,⟨6,11,16,13,2⟩,⟨6,5,13,15,1⟩,⟨8,9,3,9,7⟩,⟨8,3,7,3,1⟩,⟨11,4,11,5,1⟩]
  flip := true
  guide := ![⟨1,14,6,0⟩, ⟨6,2,6,15⟩, ⟨1,14,6,4⟩, ⟨6,15,8,6⟩, ⟨0,0,0,0⟩, ⟨1,12,14,6⟩, ⟨6,6,16,15⟩]

theorem case682_valid : case682.Valid := by decide +kernel

def case685 : GroundedRotation (entry ⟨685, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 7, ![0, 1, 2, 5, 6, 4, 8], ![false, false, false, false, false, false, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨10,13,8,17,4⟩,⟨10,8,17,12,3⟩,⟨1,12,14,6,0⟩,⟨6,11,16,13,2⟩,⟨6,5,13,15,1⟩,⟨8,9,3,9,7⟩,⟨8,3,7,3,1⟩,⟨11,4,11,5,1⟩]
  flip := true
  guide := ![⟨1,14,6,0⟩, ⟨6,2,6,15⟩, ⟨1,14,6,4⟩, ⟨0,0,0,0⟩, ⟨1,12,14,6⟩, ⟨6,15,8,6⟩, ⟨6,6,16,15⟩]

theorem case685_valid : case685.Valid := by decide +kernel

def case687 : GroundedRotation (entry ⟨687, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 7, ![0, 1, 2, 4, 5, 6, 8], ![false, false, false, false, false, false, true], ![true, true, true, true, true, true, true], ![0, 0, 1, 2, 2, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,10,2⟩,⟨10,8,17,12,3⟩,⟨1,12,14,6,0⟩,⟨6,11,16,13,2⟩,⟨6,5,13,15,1⟩,⟨8,9,3,9,7⟩,⟨8,3,7,3,1⟩,⟨11,4,11,5,1⟩]
  flip := true
  guide := ![⟨1,14,6,0⟩, ⟨6,2,6,15⟩, ⟨1,14,6,4⟩, ⟨6,15,8,6⟩, ⟨12,6,14,11⟩, ⟨1,12,14,6⟩, ⟨6,6,16,15⟩]

theorem case687_valid : case687.Valid := by decide +kernel

def case689 : GroundedRotation (entry ⟨689, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 5, ![0, 1, 2, 3, 6, 7, 8], ![false, false, false, false, false, false, false], ![false, true, true, false, true, true, true], ![0, 0, 0, 2, 3, 3], ![3, 1, 2, 0, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,13,2⟩,⟨7,5,13,15,1⟩,⟨7,13,15,10,2⟩,⟨10,8,17,9,3⟩,⟨10,9,9,12,3⟩,⟨1,12,14,6,0⟩,⟨11,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨7,2,8,10⟩, ⟨10,4,10,9⟩, ⟨0,0,0,0⟩, ⟨7,8,13,10⟩, ⟨7,15,10,8⟩, ⟨10,10,17,9⟩]

theorem case689_valid : case689.Valid := by decide +kernel

def case698 : GroundedRotation (entry ⟨698, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 7, ![0, 1, 3, 4, 5, 8, 6], ![false, false, false, false, false, false, true], ![true, false, true, true, true, false, true], ![0, 0, 1, 1, 2, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,5,8,15,1⟩,⟨10,13,15,12,4⟩,⟨1,8,17,9,0⟩,⟨1,9,9,14,0⟩,⟨1,12,14,6,0⟩,⟨5,3,1,7,3⟩,⟨5,11,13,5,1⟩,⟨5,4,5,1,3⟩]
  flip := false
  guide := ![⟨1,0,4,14⟩, ⟨0,0,0,0⟩, ⟨1,14,6,4⟩, ⟨1,9,14,4⟩, ⟨10,4,10,15⟩, ⟨0,0,0,0⟩, ⟨1,4,12,14⟩]

theorem case698_valid : case698.Valid := by decide +kernel

def case699 : GroundedRotation (entry ⟨699, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨6, 7, ![0, 1, 2, 3, 4, 5, 8], ![false, false, false, false, false, false, false], ![true, false, true, true, true, true, true], ![0, 0, 0, 1, 1, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,12,8,15,2⟩,⟨10,5,15,7,1⟩,⟨10,8,7,17,3⟩,⟨10,13,17,12,4⟩,⟨1,11,14,6,0⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,9,3,9,7⟩]
  flip := false
  guide := ![⟨1,12,14,0⟩, ⟨0,0,0,0⟩, ⟨1,4,12,14⟩, ⟨1,12,14,6⟩, ⟨12,13,15,8⟩, ⟨10,10,15,12⟩, ⟨10,17,12,15⟩]

theorem case699_valid : case699.Valid := by decide +kernel

def case700 : GroundedRotation (entry ⟨700, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 3, ![0, 2, 5, 6, 8, 7, 4], ![false, false, false, false, true, false, true], ![true, false, true, false, true, true, true], ![0, 1, 1, 2, 3, 4], ![0, 3, 2, 1, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,12,8,15,2⟩,⟨7,5,15,7,1⟩,⟨7,8,7,17,2⟩,⟨10,13,17,12,4⟩,⟨1,9,14,6,0⟩,⟨12,11,16,13,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨2,0,6,2⟩, ⟨0,0,0,0⟩, ⟨7,10,2,7⟩, ⟨0,0,0,0⟩, ⟨6,2,6,16⟩, ⟨7,15,7,2⟩, ⟨6,2,6,8⟩]

theorem case700_valid : case700.Valid := by decide +kernel

def case704 : GroundedRotation (entry ⟨704, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 4, ![0, 1, 3, 5, 7, 8, 6], ![false, false, false, false, false, false, true], ![true, false, false, true, true, true, true], ![0, 0, 1, 2, 2, 4], ![0, 2, 1, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨10,5,8,15,1⟩,⟨10,13,15,12,4⟩,⟨1,8,17,9,0⟩,⟨1,11,9,14,0⟩,⟨1,12,14,6,0⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,9,3,9,7⟩]
  flip := true
  guide := ![⟨1,0,4,9⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨10,4,10,8⟩, ⟨1,9,14,4⟩, ⟨1,17,9,4⟩, ⟨1,4,12,9⟩]

theorem case704_valid : case704.Valid := by decide +kernel

def case706 : GroundedRotation (entry ⟨706, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 5, ![1, 4, 8, 3, 6, 7, 2], ![false, false, false, false, true, false, true], ![true, true, false, true, false, true, true], ![0, 1, 2, 2, 3, 4], ![0, 1, 4, 3, 2, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,5,8,10,1⟩,⟨10,13,15,12,4⟩,⟨1,8,17,9,0⟩,⟨1,9,9,11,0⟩,⟨1,11,11,14,0⟩,⟨1,12,14,6,0⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨0,0,2,10⟩, ⟨1,9,11,0⟩, ⟨0,0,0,0⟩, ⟨1,6,0,11⟩, ⟨0,0,0,0⟩, ⟨1,11,14,0⟩, ⟨0,10,4,0⟩]

theorem case706_valid : case706.Valid := by decide +kernel

def case707 : GroundedRotation (entry ⟨707, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩]
  ground := ⟨6, 7, ![0, 1, 2, 3, 4, 5, 8], ![false, false, false, false, false, false, false], ![true, false, true, true, true, true, true], ![0, 0, 0, 1, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,12,8,10,2⟩,⟨10,5,15,7,1⟩,⟨10,8,7,17,3⟩,⟨10,13,17,12,4⟩,⟨1,11,14,6,0⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,9,3,9,7⟩]
  flip := false
  guide := ![⟨1,12,14,0⟩, ⟨0,0,0,0⟩, ⟨1,4,12,14⟩, ⟨1,12,14,6⟩, ⟨12,13,15,8⟩, ⟨10,10,15,12⟩, ⟨10,17,12,15⟩]

theorem case707_valid : case707.Valid := by decide +kernel

def case835 : GroundedRotation (entry ⟨835, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 4, ![0, 1, 2, 5, 6, 7, 8], ![false, false, false, false, false, true, true], ![true, true, true, false, false, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 4, 3, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,13,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,5,8,15,1⟩,⟨13,8,7,17,3⟩,⟨1,9,9,14,0⟩,⟨1,12,14,6,0⟩,⟨6,11,16,8,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := false
  guide := ![⟨1,6,0,9⟩, ⟨6,2,6,8⟩, ⟨1,4,9,6⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨1,9,14,6⟩, ⟨6,6,16,8⟩]

theorem case835_valid : case835.Valid := by decide +kernel

def case839 : GroundedRotation (entry ⟨839, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(4,5), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 4, ![0, 1, 2, 5, 6, 7, 8], ![false, false, false, false, false, true, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,5,10,15,0⟩,⟨0,13,15,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨5,3,1,7,3⟩,⟨5,11,8,5,1⟩,⟨5,4,5,1,3⟩,⟨13,8,7,17,3⟩,⟨1,9,9,11,0⟩,⟨1,12,14,6,0⟩]
  flip := false
  guide := ![⟨1,6,0,9⟩, ⟨6,2,6,8⟩, ⟨1,4,9,6⟩, ⟨1,9,11,6⟩, ⟨0,0,0,0⟩, ⟨1,14,6,9⟩, ⟨6,6,16,8⟩]

theorem case839_valid : case839.Valid := by decide +kernel

def case930 : GroundedRotation (entry ⟨930, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(2,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 2, ![0, 3, 7, 8, 6, 4, 5], ![false, false, false, false, true, true, true], ![true, true, true, false, true, true, true], ![0, 1, 1, 1, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,12,10,12,0⟩,⟨0,8,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,17,2⟩,⟨8,9,3,9,4⟩,⟨8,10,9,14,3⟩,⟨8,3,7,3,1⟩,⟨6,11,6,13,2⟩,⟨6,4,13,5,1⟩,⟨6,5,5,15,1⟩]
  flip := false
  guide := ![⟨0,0,2,4⟩, ⟨6,2,6,5⟩, ⟨6,5,15,2⟩, ⟨0,0,0,0⟩, ⟨0,12,4,2⟩, ⟨6,8,2,5⟩, ⟨0,2,10,4⟩]

theorem case930_valid : case930.Valid := by decide +kernel

def case931 : GroundedRotation (entry ⟨931, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(2,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 2, ![0, 3, 7, 8, 4, 5, 6], ![false, false, false, false, false, true, true], ![true, false, true, false, true, true, true], ![0, 1, 1, 1, 2, 3], ![0, 3, 2, 1, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,13,10,17,0⟩,⟨0,12,17,12,0⟩,⟨0,9,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,13,2⟩,⟨7,4,13,5,1⟩,⟨7,5,5,15,1⟩,⟨12,8,7,9,3⟩,⟨9,10,11,14,3⟩,⟨4,3,3,1,5⟩]
  flip := false
  guide := ![⟨0,0,2,4⟩, ⟨0,0,0,0⟩, ⟨7,5,15,2⟩, ⟨0,0,0,0⟩, ⟨7,2,8,5⟩, ⟨0,2,10,4⟩, ⟨0,12,4,2⟩]

theorem case931_valid : case931.Valid := by decide +kernel

def case940 : GroundedRotation (entry ⟨940, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(2,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨3, 7, ![0, 1, 2, 4, 5, 6, 8], ![false, false, false, false, false, false, true], ![true, true, true, true, false, true, true], ![0, 0, 1, 1, 2, 3], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,13,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,5,8,17,1⟩,⟨10,8,7,14,3⟩,⟨1,9,9,16,0⟩,⟨1,12,16,6,0⟩,⟨6,11,6,15,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  flip := true
  guide := ![⟨1,6,0,14⟩, ⟨6,2,6,15⟩, ⟨1,4,14,6⟩, ⟨1,14,9,6⟩, ⟨0,0,0,0⟩, ⟨10,12,7,14⟩, ⟨1,16,6,14⟩]

theorem case940_valid : case940.Valid := by decide +kernel

def case948 : GroundedRotation (entry ⟨948, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(2,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 3, ![0, 1, 4, 5, 7, 8, 6], ![false, false, false, false, true, true, false], ![true, false, true, false, true, true, true], ![0, 1, 1, 2, 3, 3], ![0, 3, 2, 1, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,13,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,15,2⟩,⟨7,5,15,17,1⟩,⟨10,8,7,9,3⟩,⟨10,9,9,14,3⟩,⟨1,12,16,6,0⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩]
  flip := false
  guide := ![⟨1,0,4,6⟩, ⟨0,0,0,0⟩, ⟨10,7,9,4⟩, ⟨0,0,0,0⟩, ⟨1,4,14,6⟩, ⟨1,16,6,4⟩, ⟨10,4,12,7⟩]

theorem case948_valid : case948.Valid := by decide +kernel

def case986 : GroundedRotation (entry ⟨986, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 7, ![1, 4, 5, 2, 8, 6, 3], ![false, false, false, true, false, true, true], ![true, true, false, true, true, false, true], ![0, 0, 1, 2, 3, 5], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,9,10,16,0⟩,⟨0,11,16,15,0⟩,⟨0,3,15,9,0⟩,⟨0,7,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,14,0⟩,⟨2,4,14,8,0⟩,⟨9,5,5,13,1⟩,⟨7,8,11,4,3⟩]
  flip := false
  guide := ![⟨0,0,2,15⟩, ⟨0,15,9,0⟩, ⟨0,0,0,0⟩, ⟨0,4,0,15⟩, ⟨0,16,15,0⟩, ⟨0,0,0,0⟩, ⟨2,0,6,14⟩]

theorem case986_valid : case986.Valid := by decide +kernel

def case987 : GroundedRotation (entry ⟨987, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 14
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,4), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 4, ![0, 2, 3, 6, 8, 7, 5], ![false, false, false, false, true, false, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 3, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,12,10,15,0⟩,⟨0,11,15,9,0⟩,⟨0,8,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,8,0⟩,⟨6,9,8,16,2⟩,⟨11,3,7,9,1⟩,⟨11,5,13,7,1⟩,⟨8,7,9,17,3⟩,⟨8,13,17,12,4⟩,⟨10,4,14,8,1⟩]
  flip := true
  guide := ![⟨0,0,2,9⟩, ⟨0,9,4,2⟩, ⟨2,6,8,2⟩, ⟨0,0,0,0⟩, ⟨6,2,8,16⟩, ⟨0,15,9,2⟩, ⟨0,2,10,9⟩]

theorem case987_valid : case987.Valid := by decide +kernel

def case988 : GroundedRotation (entry ⟨988, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨1, 4, ![0, 2, 3, 6, 7, 8, 5], ![false, false, false, false, false, true, true], ![true, true, true, false, true, true, true], ![0, 0, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,11,10,15,0⟩,⟨0,3,15,9,0⟩,⟨0,8,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,14,0⟩,⟨2,4,14,8,0⟩,⟨6,9,8,16,2⟩,⟨11,5,13,7,1⟩,⟨3,7,3,9,1⟩]
  flip := true
  guide := ![⟨0,0,2,9⟩, ⟨0,9,4,2⟩, ⟨2,8,2,6⟩, ⟨0,0,0,0⟩, ⟨0,15,9,2⟩, ⟨6,2,8,16⟩, ⟨0,2,10,9⟩]

theorem case988_valid : case988.Valid := by decide +kernel

def case991 : GroundedRotation (entry ⟨991, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,4), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 5, 8, 2, 6, 7, 3], ![false, false, false, false, true, true, true], ![true, false, false, true, true, true, true], ![0, 1, 1, 2, 2, 4], ![0, 2, 1, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,14,0⟩,⟨2,9,14,8,0⟩,⟨6,5,8,13,1⟩,⟨6,11,13,16,2⟩,⟨8,3,15,9,1⟩,⟨1,7,9,12,0⟩,⟨9,4,11,5,1⟩]
  flip := false
  guide := ![⟨2,8,2,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨1,0,4,9⟩, ⟨1,9,12,0⟩, ⟨2,14,8,0⟩, ⟨1,6,0,9⟩]

theorem case991_valid : case991.Valid := by decide +kernel

def case995 : GroundedRotation (entry ⟨995, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 12
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(7,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,6), by decide⟩, by decide +kernel⟩]
  ground := ⟨2, 3, ![0, 1, 4, 5, 8, 7, 6], ![false, false, false, false, false, true, true], ![true, false, true, true, false, true, true], ![0, 1, 1, 2, 3, 4], ![0, 1, 2, 3, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,9,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,8,0⟩,⟨6,11,8,16,2⟩,⟨6,13,16,15,2⟩,⟨9,3,7,9,1⟩,⟨9,8,9,4,7⟩,⟨1,12,12,6,0⟩,⟨10,7,14,11,3⟩,⟨10,4,11,5,1⟩,⟨11,5,5,13,1⟩]
  flip := false
  guide := ![⟨1,0,4,6⟩, ⟨0,0,0,0⟩, ⟨9,7,9,4⟩, ⟨9,4,10,7⟩, ⟨0,0,0,0⟩, ⟨9,15,7,4⟩, ⟨1,4,12,6⟩]

theorem case995_valid : case995.Valid := by decide +kernel

def case1007 : GroundedRotation (entry ⟨1007, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,7), by decide⟩, by decide +kernel⟩, ⟨⟨(6,8), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨0, 4, ![1, 5, 7, 8, 2, 3, 6], ![false, false, true, true, false, true, false], ![true, false, true, false, true, true, true], ![0, 1, 1, 1, 2, 3], ![0, 3, 2, 1, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,16,0⟩,⟨2,9,16,13,0⟩,⟨2,5,13,8,0⟩,⟨6,11,15,10,2⟩,⟨8,3,17,12,1⟩,⟨1,7,9,14,0⟩,⟨9,4,11,5,1⟩]
  flip := false
  guide := ![⟨2,8,2,0⟩, ⟨0,0,0,0⟩, ⟨1,9,14,0⟩, ⟨0,0,0,0⟩, ⟨1,0,4,9⟩, ⟨1,6,0,9⟩, ⟨1,12,9,0⟩]

theorem case1007_valid : case1007.Valid := by decide +kernel

def case1008 : GroundedRotation (entry ⟨1008, by decide⟩) where
  k := 6
  fits := by decide
  lastEdge := 13
  spine := ![⟨⟨(0,1), by decide⟩, by decide +kernel⟩, ⟨⟨(0,2), by decide⟩, by decide +kernel⟩, ⟨⟨(0,3), by decide⟩, by decide +kernel⟩, ⟨⟨(1,4), by decide⟩, by decide +kernel⟩, ⟨⟨(1,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,5), by decide⟩, by decide +kernel⟩, ⟨⟨(2,6), by decide⟩, by decide +kernel⟩, ⟨⟨(3,7), by decide⟩, by decide +kernel⟩, ⟨⟨(3,8), by decide⟩, by decide +kernel⟩, ⟨⟨(4,6), by decide⟩, by decide +kernel⟩, ⟨⟨(4,8), by decide⟩, by decide +kernel⟩, ⟨⟨(6,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,7), by decide⟩, by decide +kernel⟩, ⟨⟨(5,8), by decide⟩, by decide +kernel⟩]
  ground := ⟨4, 5, ![0, 1, 2, 3, 6, 7, 8], ![false, false, false, false, false, false, false], ![false, true, true, false, true, true, true], ![0, 0, 0, 2, 3, 3], ![3, 1, 2, 0, 4, 5, 6]⟩
  center := 0
  seed := ![1,2,3]
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,16,0⟩,⟨2,9,16,8,0⟩,⟨6,5,13,15,1⟩,⟨6,11,15,10,2⟩,⟨8,3,17,9,1⟩,⟨8,7,9,12,3⟩,⟨9,4,11,5,1⟩]
  flip := false
  guide := ![⟨0,0,0,0⟩, ⟨6,2,8,10⟩, ⟨8,4,10,9⟩, ⟨0,0,0,0⟩, ⟨6,8,13,10⟩, ⟨6,15,10,8⟩, ⟨8,10,17,9⟩]

theorem case1008_valid : case1008.Valid := by decide +kernel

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
  ⟨⟨19,by decide⟩,case19,case19_valid⟩,
  ⟨⟨20,by decide⟩,case20,case20_valid⟩,
  ⟨⟨21,by decide⟩,case21,case21_valid⟩,
  ⟨⟨23,by decide⟩,case23,case23_valid⟩,
  ⟨⟨24,by decide⟩,case24,case24_valid⟩,
  ⟨⟨25,by decide⟩,case25,case25_valid⟩,
  ⟨⟨26,by decide⟩,case26,case26_valid⟩,
  ⟨⟨27,by decide⟩,case27,case27_valid⟩,
  ⟨⟨28,by decide⟩,case28,case28_valid⟩,
  ⟨⟨30,by decide⟩,case30,case30_valid⟩,
  ⟨⟨31,by decide⟩,case31,case31_valid⟩,
  ⟨⟨33,by decide⟩,case33,case33_valid⟩,
  ⟨⟨34,by decide⟩,case34,case34_valid⟩,
  ⟨⟨37,by decide⟩,case37,case37_valid⟩,
  ⟨⟨38,by decide⟩,case38,case38_valid⟩,
  ⟨⟨40,by decide⟩,case40,case40_valid⟩,
  ⟨⟨47,by decide⟩,case47,case47_valid⟩,
  ⟨⟨55,by decide⟩,case55,case55_valid⟩,
  ⟨⟨56,by decide⟩,case56,case56_valid⟩,
  ⟨⟨65,by decide⟩,case65,case65_valid⟩,
  ⟨⟨75,by decide⟩,case75,case75_valid⟩,
  ⟨⟨76,by decide⟩,case76,case76_valid⟩,
  ⟨⟨77,by decide⟩,case77,case77_valid⟩,
  ⟨⟨79,by decide⟩,case79,case79_valid⟩,
  ⟨⟨87,by decide⟩,case87,case87_valid⟩,
  ⟨⟨91,by decide⟩,case91,case91_valid⟩,
  ⟨⟨95,by decide⟩,case95,case95_valid⟩,
  ⟨⟨97,by decide⟩,case97,case97_valid⟩,
  ⟨⟨98,by decide⟩,case98,case98_valid⟩,
  ⟨⟨99,by decide⟩,case99,case99_valid⟩,
  ⟨⟨100,by decide⟩,case100,case100_valid⟩,
  ⟨⟨102,by decide⟩,case102,case102_valid⟩,
  ⟨⟨103,by decide⟩,case103,case103_valid⟩,
  ⟨⟨104,by decide⟩,case104,case104_valid⟩,
  ⟨⟨106,by decide⟩,case106,case106_valid⟩,
  ⟨⟨107,by decide⟩,case107,case107_valid⟩,
  ⟨⟨109,by decide⟩,case109,case109_valid⟩,
  ⟨⟨110,by decide⟩,case110,case110_valid⟩,
  ⟨⟨113,by decide⟩,case113,case113_valid⟩,
  ⟨⟨115,by decide⟩,case115,case115_valid⟩,
  ⟨⟨116,by decide⟩,case116,case116_valid⟩,
  ⟨⟨118,by decide⟩,case118,case118_valid⟩,
  ⟨⟨121,by decide⟩,case121,case121_valid⟩,
  ⟨⟨124,by decide⟩,case124,case124_valid⟩,
  ⟨⟨127,by decide⟩,case127,case127_valid⟩,
  ⟨⟨128,by decide⟩,case128,case128_valid⟩,
  ⟨⟨130,by decide⟩,case130,case130_valid⟩,
  ⟨⟨131,by decide⟩,case131,case131_valid⟩,
  ⟨⟨133,by decide⟩,case133,case133_valid⟩,
  ⟨⟨135,by decide⟩,case135,case135_valid⟩,
  ⟨⟨136,by decide⟩,case136,case136_valid⟩,
  ⟨⟨138,by decide⟩,case138,case138_valid⟩,
  ⟨⟨142,by decide⟩,case142,case142_valid⟩,
  ⟨⟨144,by decide⟩,case144,case144_valid⟩,
  ⟨⟨187,by decide⟩,case187,case187_valid⟩,
  ⟨⟨189,by decide⟩,case189,case189_valid⟩,
  ⟨⟨191,by decide⟩,case191,case191_valid⟩,
  ⟨⟨194,by decide⟩,case194,case194_valid⟩,
  ⟨⟨195,by decide⟩,case195,case195_valid⟩,
  ⟨⟨196,by decide⟩,case196,case196_valid⟩,
  ⟨⟨199,by decide⟩,case199,case199_valid⟩,
  ⟨⟨200,by decide⟩,case200,case200_valid⟩,
  ⟨⟨202,by decide⟩,case202,case202_valid⟩,
  ⟨⟨205,by decide⟩,case205,case205_valid⟩,
  ⟨⟨206,by decide⟩,case206,case206_valid⟩,
  ⟨⟨208,by decide⟩,case208,case208_valid⟩,
  ⟨⟨240,by decide⟩,case240,case240_valid⟩,
  ⟨⟨242,by decide⟩,case242,case242_valid⟩,
  ⟨⟨243,by decide⟩,case243,case243_valid⟩,
  ⟨⟨245,by decide⟩,case245,case245_valid⟩,
  ⟨⟨248,by decide⟩,case248,case248_valid⟩,
  ⟨⟨251,by decide⟩,case251,case251_valid⟩,
  ⟨⟨252,by decide⟩,case252,case252_valid⟩,
  ⟨⟨254,by decide⟩,case254,case254_valid⟩,
  ⟨⟨255,by decide⟩,case255,case255_valid⟩,
  ⟨⟨256,by decide⟩,case256,case256_valid⟩,
  ⟨⟨258,by decide⟩,case258,case258_valid⟩,
  ⟨⟨259,by decide⟩,case259,case259_valid⟩,
  ⟨⟨262,by decide⟩,case262,case262_valid⟩,
  ⟨⟨263,by decide⟩,case263,case263_valid⟩,
  ⟨⟨264,by decide⟩,case264,case264_valid⟩,
  ⟨⟨265,by decide⟩,case265,case265_valid⟩,
  ⟨⟨267,by decide⟩,case267,case267_valid⟩,
  ⟨⟨268,by decide⟩,case268,case268_valid⟩,
  ⟨⟨269,by decide⟩,case269,case269_valid⟩,
  ⟨⟨270,by decide⟩,case270,case270_valid⟩,
  ⟨⟨273,by decide⟩,case273,case273_valid⟩,
  ⟨⟨274,by decide⟩,case274,case274_valid⟩,
  ⟨⟨275,by decide⟩,case275,case275_valid⟩,
  ⟨⟨278,by decide⟩,case278,case278_valid⟩,
  ⟨⟨280,by decide⟩,case280,case280_valid⟩,
  ⟨⟨283,by decide⟩,case283,case283_valid⟩,
  ⟨⟨284,by decide⟩,case284,case284_valid⟩,
  ⟨⟨287,by decide⟩,case287,case287_valid⟩,
  ⟨⟨289,by decide⟩,case289,case289_valid⟩,
  ⟨⟨290,by decide⟩,case290,case290_valid⟩,
  ⟨⟨292,by decide⟩,case292,case292_valid⟩,
  ⟨⟨294,by decide⟩,case294,case294_valid⟩,
  ⟨⟨297,by decide⟩,case297,case297_valid⟩,
  ⟨⟨299,by decide⟩,case299,case299_valid⟩,
  ⟨⟨300,by decide⟩,case300,case300_valid⟩,
  ⟨⟨302,by decide⟩,case302,case302_valid⟩,
  ⟨⟨304,by decide⟩,case304,case304_valid⟩,
  ⟨⟨305,by decide⟩,case305,case305_valid⟩,
  ⟨⟨306,by decide⟩,case306,case306_valid⟩,
  ⟨⟨309,by decide⟩,case309,case309_valid⟩,
  ⟨⟨310,by decide⟩,case310,case310_valid⟩,
  ⟨⟨311,by decide⟩,case311,case311_valid⟩,
  ⟨⟨313,by decide⟩,case313,case313_valid⟩,
  ⟨⟨315,by decide⟩,case315,case315_valid⟩,
  ⟨⟨317,by decide⟩,case317,case317_valid⟩,
  ⟨⟨319,by decide⟩,case319,case319_valid⟩,
  ⟨⟨321,by decide⟩,case321,case321_valid⟩,
  ⟨⟨322,by decide⟩,case322,case322_valid⟩,
  ⟨⟨324,by decide⟩,case324,case324_valid⟩,
  ⟨⟨325,by decide⟩,case325,case325_valid⟩,
  ⟨⟨327,by decide⟩,case327,case327_valid⟩,
  ⟨⟨328,by decide⟩,case328,case328_valid⟩,
  ⟨⟨334,by decide⟩,case334,case334_valid⟩,
  ⟨⟨337,by decide⟩,case337,case337_valid⟩,
  ⟨⟨341,by decide⟩,case341,case341_valid⟩,
  ⟨⟨344,by decide⟩,case344,case344_valid⟩,
  ⟨⟨353,by decide⟩,case353,case353_valid⟩,
  ⟨⟨356,by decide⟩,case356,case356_valid⟩,
  ⟨⟨358,by decide⟩,case358,case358_valid⟩,
  ⟨⟨359,by decide⟩,case359,case359_valid⟩,
  ⟨⟨361,by decide⟩,case361,case361_valid⟩,
  ⟨⟨362,by decide⟩,case362,case362_valid⟩,
  ⟨⟨366,by decide⟩,case366,case366_valid⟩,
  ⟨⟨370,by decide⟩,case370,case370_valid⟩,
  ⟨⟨371,by decide⟩,case371,case371_valid⟩,
  ⟨⟨375,by decide⟩,case375,case375_valid⟩,
  ⟨⟨380,by decide⟩,case380,case380_valid⟩,
  ⟨⟨382,by decide⟩,case382,case382_valid⟩,
  ⟨⟨390,by decide⟩,case390,case390_valid⟩,
  ⟨⟨393,by decide⟩,case393,case393_valid⟩,
  ⟨⟨394,by decide⟩,case394,case394_valid⟩,
  ⟨⟨396,by decide⟩,case396,case396_valid⟩,
  ⟨⟨399,by decide⟩,case399,case399_valid⟩,
  ⟨⟨400,by decide⟩,case400,case400_valid⟩,
  ⟨⟨413,by decide⟩,case413,case413_valid⟩,
  ⟨⟨414,by decide⟩,case414,case414_valid⟩,
  ⟨⟨418,by decide⟩,case418,case418_valid⟩,
  ⟨⟨422,by decide⟩,case422,case422_valid⟩,
  ⟨⟨425,by decide⟩,case425,case425_valid⟩,
  ⟨⟨426,by decide⟩,case426,case426_valid⟩,
  ⟨⟨428,by decide⟩,case428,case428_valid⟩,
  ⟨⟨432,by decide⟩,case432,case432_valid⟩,
  ⟨⟨435,by decide⟩,case435,case435_valid⟩,
  ⟨⟨436,by decide⟩,case436,case436_valid⟩,
  ⟨⟨442,by decide⟩,case442,case442_valid⟩,
  ⟨⟨444,by decide⟩,case444,case444_valid⟩,
  ⟨⟨445,by decide⟩,case445,case445_valid⟩,
  ⟨⟨546,by decide⟩,case546,case546_valid⟩,
  ⟨⟨548,by decide⟩,case548,case548_valid⟩,
  ⟨⟨552,by decide⟩,case552,case552_valid⟩,
  ⟨⟨580,by decide⟩,case580,case580_valid⟩,
  ⟨⟨610,by decide⟩,case610,case610_valid⟩,
  ⟨⟨637,by decide⟩,case637,case637_valid⟩,
  ⟨⟨652,by decide⟩,case652,case652_valid⟩,
  ⟨⟨653,by decide⟩,case653,case653_valid⟩,
  ⟨⟨661,by decide⟩,case661,case661_valid⟩,
  ⟨⟨666,by decide⟩,case666,case666_valid⟩,
  ⟨⟨668,by decide⟩,case668,case668_valid⟩,
  ⟨⟨679,by decide⟩,case679,case679_valid⟩,
  ⟨⟨682,by decide⟩,case682,case682_valid⟩,
  ⟨⟨685,by decide⟩,case685,case685_valid⟩,
  ⟨⟨687,by decide⟩,case687,case687_valid⟩,
  ⟨⟨689,by decide⟩,case689,case689_valid⟩,
  ⟨⟨698,by decide⟩,case698,case698_valid⟩,
  ⟨⟨699,by decide⟩,case699,case699_valid⟩,
  ⟨⟨700,by decide⟩,case700,case700_valid⟩,
  ⟨⟨704,by decide⟩,case704,case704_valid⟩,
  ⟨⟨706,by decide⟩,case706,case706_valid⟩,
  ⟨⟨707,by decide⟩,case707,case707_valid⟩,
  ⟨⟨835,by decide⟩,case835,case835_valid⟩,
  ⟨⟨839,by decide⟩,case839,case839_valid⟩,
  ⟨⟨930,by decide⟩,case930,case930_valid⟩,
  ⟨⟨931,by decide⟩,case931,case931_valid⟩,
  ⟨⟨940,by decide⟩,case940,case940_valid⟩,
  ⟨⟨948,by decide⟩,case948,case948_valid⟩,
  ⟨⟨986,by decide⟩,case986,case986_valid⟩,
  ⟨⟨987,by decide⟩,case987,case987_valid⟩,
  ⟨⟨988,by decide⟩,case988,case988_valid⟩,
  ⟨⟨991,by decide⟩,case991,case991_valid⟩,
  ⟨⟨995,by decide⟩,case995,case995_valid⟩,
  ⟨⟨1007,by decide⟩,case1007,case1007_valid⟩,
  ⟨⟨1008,by decide⟩,case1008,case1008_valid⟩]

def indices : List ℕ := rows.map (fun r => r.index.val)

theorem impossible {r : ℝ} (chosen : NinePeelingCounterexample r) (hr : IsRoot9 r)
    {w : RotationWitness 9} {i : Fin NineCatalogue.size}
    (hmatch : w.Matches (entry i) chosen.walk.length chosen.leaf.state)
    (hi : i.val ∈ indices) : False := by
  apply impossible_of_certified_rotation rows hi chosen _ _ hmatch
  · have h := nine_coherence_gt_63_div_100 chosen.packing.val chosen.packing.property.1
    linarith only [h]
  · linarith only [hr.2.1]

end LinePackings.NineGroundedCases
