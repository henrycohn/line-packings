module

public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.DimensionThree.Nine.PeelingSelection
public import LinePackings.Census.NineCatalogueData
public import LinePackings.DimensionThree.Nine.GramExclusions
import LinePackings.DimensionThree.Nine.CoherenceBound

/-! # First-order descent on the active core of nine-line map 68

-/

@[expose] public section
namespace LinePackings.NineMotionCase
open RankThreeGram Census

def proposal : MotionPlan 9 where
  edges := 0xa100a410424145
  sides := 0x18f504000001ae334231e104c784000001cb4893396248f5057a841000001499c200000000000000000000000000000000000000000000000000000000000005118118a1040000010d31c4b08b04869c000000000016984700000111181404604608010cb4880000014812002d220000000000016030922841000000000000c92084184712030800000524008000000000003100244600c20801
  joins := [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,5,10,15,0⟩,⟨0,13,15,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨5,3,1,7,3⟩,⟨5,11,8,5,1⟩,⟨5,4,5,1,3⟩,⟨13,8,7,12,3⟩,⟨1,9,9,11,0⟩,⟨1,12,14,6,0⟩]
  tree := .split (182869085081844) (.box (.close 1 0x3120)) (.split (185639009958909) (.box (.close 6 0x716261327241213061203210)) (.box (.split 0 0x0 1 6 (-90717629325189) (.split 1 0x4361 3 4 (88302873812252) (.close 25 0x7253524370434375507471546573706340715321502174607043715261426042407152414321746021307265326552437043) (.close 8 0x61323210216461434361614343616143)) (.close 28 0x5271726150617451702153766175436272616540617571327261506165405240605340626132654032102174705360537132436172615061))))
  cuts := [
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [0, 14, 13, 2], 1⟩,
    .sector ⟨6, [0, 14, 13, 2], 2⟩,
    .sector ⟨6, [14, 13, 2, 0], 2⟩,
    .sector ⟨8, [2, 13, 5, 10], 1⟩,
    .sector ⟨8, [2, 13, 5, 10], 2⟩,
    .sector ⟨8, [13, 5, 10, 2], 2⟩,
    .sector ⟨8, [5, 10, 2, 13], 1⟩,
    .sector ⟨12, [4, 15, 7, 9], 1⟩,
    .sector ⟨12, [4, 15, 7, 9], 2⟩,
    .sector ⟨12, [15, 7, 9, 4], 2⟩]
  motions := [
    Motion.ofRows 9 #[0x5c6c444364a60caf9486184cf8a4b3cc515e2f800000,0x7065d1a235d482294c0332355079d27330000012f0c1,0x631fb450a245e6f2126e264f36bc000000dd958b5ba5,0x6e971116064ec69e000010000013f74e3f8f8c1154e,0x4ff134fa7c8089788000007f94cc1a949450c053b49b,0x2927f0497de00000112b915090e97d3041a98b191d42,0x487ce00000070df6cd457730d87d329f367b855cc27d,0x673612897613f5fe451aa59218912873577043,0x0],
    Motion.ofRows 9 #[0x60271146a815c243440aa315c110abbcf4ac17c00000,0x4f13e600000071d390c5193e87fd3c2ba00000014e34,0x5e4dd91eb39628fcc541270df168000004f941cadf27,0x48202cc38997025f99afc6000001cfb893507812c2ff,0x70cf50d1af948a64400000660b513097e313db1ca822,0x2a3c393e353000000632f611e96d8ca1545f345763e3,0x8561c000004fc3c0f8528435d101f4347faf193940e,0x1167662a862845bc318f7797b1504fbe798ae36,0x0]]

set_option maxRecDepth 32000 in
theorem verified : proposal.Valid (NineCatalogue.entry ⟨68,by decide⟩) NineGramObstructions.bounds := by
  decide +kernel

theorem impossible {r : ℝ} (s : NinePeelingCounterexample r) (hr : IsRoot9 r)
    {w : RotationWitness 9} (hm : w.Matches (NineCatalogue.entry ⟨68,by decide⟩) s.walk.length s.leaf.state) : False :=
  proposal.impossible s hm (NineGramObstructions.coherence_mem hr _ s.packing.property.1 s.competitive)
    ((by norm_num : (0:ℝ) < 63/100).trans (nine_coherence_gt_63_div_100 _ s.packing.property.1)) verified

end LinePackings.NineMotionCase
