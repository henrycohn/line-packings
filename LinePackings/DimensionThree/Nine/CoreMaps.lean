module

public import LinePackings.Geometry.Gram.RankThreeFrameReplay
public import LinePackings.DimensionThree.Nine.CommonCore
public import LinePackings.DimensionThree.Nine.GroundedCases

/-! # Signed angular contractions and candidate-frame checks -/

@[expose] public section
namespace LinePackings.NineCoreMaps
open RankThreeGram Census

abbrev entry := NineGroundedCases.entry
abbrev bounds := NineCommonCore.bounds

def acceptsFrame (f : Bool) (p : FrameRelabel 9) := NineCommonCore.check f p

def case2 : FrameProof 9 where
  edges := 0x9429024145
  sides := 0x53501147684691410000000000000000123501000000000000000000000000000000000000000000000000004114100000000000000000000000000000000000000000000000000000000000012204150020440801000000380814e200420801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,13,0⟩,⟨0,5,13,7,0⟩,⟨0,7,7,10,0⟩,⟨0,9,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,4,6,11,1⟩,⟨6,10,11,8,2⟩,⟨5,3,1,7,3⟩,⟨9,8,9,4,10⟩]
  tree := .split (182868989279302) (.box (.close 1 0x4210)) (.split (185638866255097) (.box (.close 1 0x4210)) (.split (187023804742994) (.box (.close 1 0x4210)) (.split (187716273986943) (.box (.close 1 0x4210)) (.split (188062508608917) (.box (.close 1 0x4210)) (.split (188235625919904) (.box (.close 1 0x4210)) (.split (188322184575398) (.box (.close 1 0x4210)) (.split (188365463903145) (.box (.close 1 0x4210)) (.split (188387103567018) (.box (.close 1 0x4210)) (.split (188397923398955) (.box (.close 1 0x4210)) (.split (188403333314923) (.box (.close 1 0x4210)) (.split (188406038272907) (.box (.close 1 0x4210)) (.split (188407390751899) (.box (.close 1 0x4210)) (.split (188408066991395) (.box (.close 1 0x4210)) (.split (188408405111143) (.box (.close 1 0x4210)) (.split (188408574171017) (.box (.close 1 0x4210)) (.split (188408658700954) (.box (.close 1 0x4210)) (.split (188408700965923) (.box (.close 1 0x4210)) (.split (188408722098407) (.box (.close 1 0x4210)) (.split (188408732664649) (.box (.close 1 0x4210)) (.split (188408737947770) (.box (.close 1 0x4210)) (.split (188408740589331) (.box (.close 1 0x4210)) (.split (188408741910111) (.box (.close 1 0x4210)) (.split (188408742570501) (.box (.close 1 0x4210)) (.box (.close 7 0x3210604250424021213043653265)))))))))))))))))))))))))
  cuts := [
    .sector ⟨4, [0, 10, 9, 12], 2⟩,
    .sector ⟨8, [2, 11, 5, 13], 2⟩,
    .fan ⟨8,11,5,13⟩]
  placements := [(false, ⟨⟨![4, 2, 0, 6, 3, 5, 1, 7, 8], ![2, 6, 1, 4, 0, 5, 3, 7, 8], by decide, by decide⟩,![false,false,false,false,false,true,true,false,false]⟩)]

set_option maxRecDepth 32000 in
theorem case2_valid : case2.Valid acceptsFrame (entry ⟨2,by decide⟩) bounds := by
  decide +kernel

def case6 : FrameProof 9 where
  edges := 0x21412464145
  sides := 0xed5052354100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a84100000122841540204508010000000000000938400000004485488010000000000000000020801
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,13,10,13,0⟩,⟨0,5,13,7,0⟩,⟨0,8,7,9,0⟩,⟨0,10,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,12,8,10,2⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,9,3,9,7⟩,⟨10,11,11,4,9⟩]
  tree := .split (182868989279302) (.box (.close 1 0x5210)) (.split (185638866255097) (.box (.close 1 0x5210)) (.split (187023804742994) (.box (.close 1 0x5210)) (.split (187716273986943) (.box (.close 1 0x5210)) (.split (188062508608917) (.box (.close 1 0x4210)) (.split (188235625919904) (.box (.close 1 0x4210)) (.split (188322184575398) (.box (.close 1 0x4210)) (.split (188365463903145) (.box (.close 1 0x4210)) (.split (188387103567018) (.box (.close 1 0x4210)) (.split (188397923398955) (.box (.close 1 0x4210)) (.split (188403333314923) (.box (.close 1 0x4210)) (.split (188406038272907) (.box (.close 1 0x4210)) (.split (188407390751899) (.box (.close 1 0x4210)) (.split (188408066991395) (.box (.close 1 0x4210)) (.split (188408405111143) (.box (.close 1 0x4210)) (.split (188408574171017) (.box (.close 1 0x4210)) (.split (188408658700954) (.box (.close 1 0x4210)) (.split (188408700965923) (.box (.close 1 0x4210)) (.split (188408722098407) (.box (.close 1 0x4210)) (.split (188408732664649) (.box (.close 1 0x4210)) (.split (188408737947770) (.box (.close 1 0x4210)) (.split (188408740589331) (.box (.close 1 0x4210)) (.split (188408741910111) (.box (.close 1 0x4210)) (.box (.close 5 0x61536053605250213240))))))))))))))))))))))))
  cuts := [
    .sector ⟨4, [0, 9, 11, 12], 2⟩,
    .sector ⟨6, [12, 8, 2, 0], 2⟩,
    .sector ⟨8, [6, 5, 10, 2], 1⟩,
    .fan ⟨4,9,11,12⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,5,10,2⟩,
    .fan ⟨8,10,2,6⟩]
  placements := [(false, ⟨⟨![1, 3, 6, 0, 2, 4, 5, 7, 8], ![3, 0, 4, 1, 5, 6, 2, 7, 8], by decide, by decide⟩,![false,true,true,true,true,false,true,false,false]⟩)]

set_option maxRecDepth 32000 in
theorem case6_valid : case6.Valid acceptsFrame (entry ⟨6,by decide⟩) bounds := by
  decide +kernel

def case7 : FrameProof 9 where
  edges := 0x21410464145
  sides := 0xed504000000000000000000000000000000000000000000000000000000000000000000000001493840000012a104000000000003a84100000000000000000000000000000000000938411121004485488010000000000000000020801
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,11,10,13,0⟩,⟨0,5,13,7,0⟩,⟨0,8,7,9,0⟩,⟨0,10,9,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨11,4,8,5,1⟩,⟨5,3,1,7,3⟩,⟨8,9,3,9,7⟩]
  tree := .split (182868989279302) (.box (.close 1 0x4120)) (.split (185638866255097) (.box (.close 1 0x4120)) (.split (187023804742994) (.box (.close 1 0x4120)) (.split (187716273986943) (.box (.close 1 0x4120)) (.split (188062508608917) (.box (.close 1 0x4120)) (.split (188235625919904) (.box (.close 1 0x4120)) (.split (188322184575398) (.box (.close 1 0x4120)) (.split (188365463903145) (.box (.close 1 0x4120)) (.split (188387103567018) (.box (.close 1 0x4120)) (.split (188397923398955) (.box (.close 1 0x4120)) (.split (188403333314923) (.box (.close 1 0x4120)) (.split (188406038272907) (.box (.close 1 0x4120)) (.split (188407390751899) (.box (.close 1 0x4120)) (.split (188408066991395) (.box (.close 1 0x4120)) (.split (188408405111143) (.box (.close 1 0x4120)) (.split (188408574171017) (.box (.close 1 0x4120)) (.split (188408658700954) (.box (.close 1 0x4120)) (.split (188408700965923) (.box (.close 1 0x4120)) (.split (188408722098407) (.box (.close 1 0x4120)) (.split (188408732664649) (.box (.close 1 0x4120)) (.split (188408737947770) (.box (.close 1 0x4120)) (.split (188408740589331) (.box (.close 1 0x4120)) (.split (188408741910111) (.box (.close 1 0x4120)) (.box (.close 6 0x526164536153524132402140))))))))))))))))))))))))
  cuts := [
    .sector ⟨6, [12, 8, 2, 0], 1⟩,
    .sector ⟨6, [12, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 5, 10], 2⟩,
    .sector ⟨8, [6, 5, 10, 2], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,10,2,6⟩]
  placements := [(false, ⟨⟨![1, 4, 2, 5, 6, 3, 0, 7, 8], ![6, 0, 2, 5, 1, 3, 4, 7, 8], by decide, by decide⟩,![false,true,false,true,false,false,true,false,false]⟩)]

set_option maxRecDepth 32000 in
theorem case7_valid : case7.Valid acceptsFrame (entry ⟨7,by decide⟩) bounds := by
  decide +kernel

def case9 : FrameProof 9 where
  edges := 0x1a409445055
  sides := 0x3100246030820801
  joins := [⟨0,3,0,2,4⟩,⟨0,8,2,4,0⟩,⟨0,1,4,0,2⟩,⟨3,2,0,8,2⟩,⟨3,6,8,2,0⟩,⟨8,10,10,4,2⟩,⟨1,14,12,9,0⟩,⟨1,4,9,3,0⟩,⟨1,9,3,11,0⟩,⟨1,12,11,6,0⟩,⟨2,13,6,8,0⟩,⟨6,7,1,7,2⟩,⟨6,15,7,10,1⟩,⟨6,11,13,5,1⟩,⟨6,5,5,1,2⟩]
  tree := .split (182868989279302) (.box (.close 2 0x31203210)) (.split (185638866255097) (.box (.close 1 0x3120)) (.split (187023804742994) (.box (.close 1 0x3120)) (.split (187716273986943) (.box (.close 1 0x3120)) (.split (188062508608917) (.box (.close 1 0x3120)) (.split (188235625919904) (.box (.close 1 0x3120)) (.split (188322184575398) (.box (.close 1 0x3120)) (.split (188365463903145) (.box (.close 1 0x3120)) (.split (188387103567018) (.box (.close 1 0x3120)) (.split (188397923398955) (.box (.close 1 0x3120)) (.split (188403333314923) (.box (.close 1 0x3120)) (.split (188406038272907) (.box (.close 1 0x3120)) (.split (188407390751899) (.box (.close 1 0x3120)) (.split (188408066991395) (.box (.close 1 0x3120)) (.split (188408405111143) (.box (.close 1 0x3120)) (.split (188408574171017) (.box (.close 1 0x3120)) (.split (188408658700954) (.box (.close 1 0x3120)) (.split (188408700965923) (.box (.close 1 0x3120)) (.split (188408722098407) (.box (.close 1 0x3120)) (.split (188408732664649) (.box (.close 1 0x3120)) (.split (188408737947770) (.box (.close 1 0x3120)) (.split (188408740589331) (.box (.close 1 0x3120)) (.split (188408741910111) (.box (.close 1 0x3120)) (.box (.close 0 0x0))))))))))))))))))))))))
  cuts := [
    .fan ⟨4,0,2,10⟩,
    .fan ⟨8,0,6,13⟩,
    .fan ⟨8,2,0,6⟩,
    .fan ⟨10,12,4,2⟩,
    .fan ⟨12,4,10,7⟩,
    .fan ⟨12,10,7,9⟩]
  placements := [(false, ⟨⟨![0, 1, 5, 2, 6, 4, 3, 7, 8], ![0, 1, 3, 6, 5, 2, 4, 7, 8], by decide, by decide⟩,![false,true,true,true,true,false,true,false,false]⟩)]

set_option maxRecDepth 32000 in
theorem case9_valid : case9.Valid acceptsFrame (entry ⟨9,by decide⟩) bounds := by
  decide +kernel

def rows : List (CheckedFrameProof entry acceptsFrame bounds) := [
  ⟨⟨2,by decide⟩,case2,case2_valid⟩,
  ⟨⟨6,by decide⟩,case6,case6_valid⟩,
  ⟨⟨7,by decide⟩,case7,case7_valid⟩,
  ⟨⟨9,by decide⟩,case9,case9_valid⟩]

def indices := rows.map (fun row => row.index.val)

private theorem outside : ∀ row ∈ rows, ∀ a ∈ row.proof.placements,
    NineCommonCore.NoOuterContacts (entry row.index) a.2 := by decide +kernel

theorem confined {r : ℝ} (s : NinePeelingCounterexample r) (hr : IsRoot9 r)
    {w : RotationWitness 9} {i : Fin NineCatalogue.size}
    (hm : w.Matches (entry i) s.walk.length s.leaf.state) (hi : i.val ∈ indices) :
    NineCommonCore.Confined s.packing.val := by
  obtain ⟨row,hrow,he⟩ := List.mem_map.mp hi
  obtain rfl : row.index = i := Fin.ext he
  exact NineCommonCore.confined_of_plan s hr hm row.proof row.valid (outside row hrow)

end LinePackings.NineCoreMaps
