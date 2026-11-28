module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part00
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part01
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part02
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part03
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part04
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part05
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part06
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part07
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part08
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part09
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part10
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part11
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part12
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part13
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part14
public import LinePackings.Certificates.Direct.TwelveMotion.Row30484.Part15
public import LinePackings.Certificates.Direct.TwelveMotion.Sound

/-! # Motion descent on the selected twelve-line packing at row 30484
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30484
open Census Census.PackedDisk RankThreeGram

def tree : CoherenceTree 12 := .split 206675934366493 (.split 205231908752503 (.split 204509895945508 (.split 204148889542011 (.split 203968386340262 (.split 203878134739388 (box0) (box1)) (.split 204058637941136 (box2) (box3))) (.split 204329392743759 (.split 204239141142885 (box4) (box5)) (.split 204419644344633 (box6) (box7)))) (.split 204870902349005 (.split 204690399147256 (.split 204600147546382 (box8) (box9)) (.split 204780650748130 (box10) (box11))) (.split 205051405550754 (.split 204961153949879 (box12) (box13)) (.split 205141657151628 (box14) (box15))))) (.split 205953921559498 (.split 205592915156000 (.split 205412411954251 (.split 205322160353377 (box16) (box17)) (.split 205502663555125 (box18) (box19))) (.split 205773418357749 (.split 205683166756874 (box20) (box21)) (.split 205863669958623 (box22) (box23)))) (.split 206314927962995 (.split 206134424761246 (.split 206044173160372 (box24) (box25)) (.split 206224676362120 (box26) (box27))) (.split 206495431164744 (.split 206405179563869 (box28) (box29)) (.split 206585682765618 (box30) (box31)))))) (.split 208119959980483 (.split 207397947173488 (.split 207036940769990 (.split 206856437568241 (.split 206766185967367 (box32) (box33)) (.split 206946689169115 (box34) (box35))) (.split 207217443971739 (.split 207127192370864 (box36) (box37)) (.split 207307695572613 (box38) (box39)))) (.split 207758953576985 (.split 207578450375236 (.split 207488198774362 (box40) (box41)) (.split 207668701976110 (box42) (box43))) (.split 207939456778734 (.split 207849205177859 (box44) (box45)) (.split 208029708379608 (box46) (box47))))) (.split 208841972787478 (.split 208480966383980 (.split 208300463182231 (.split 208210211581357 (box48) (box49)) (.split 208390714783105 (box50) (box51))) (.split 208661469585729 (.split 208571217984854 (box52) (box53)) (.split 208751721186603 (box54) (box55)))) (.split 209202979190975 (.split 209022475989226 (.split 208932224388352 (box56) (box57)) (.split 209112727590100 (box58) (box59))) (.split 209383482392724 (.split 209293230791849 (box60) (box61)) (.split 209473733993598 (box62) (box63))))))

def plan : MotionPlan 12 where
  edges := code.edges
  sides := sides
  joins := joins
  tree := tree
  cuts := cuts
  motions := motions

theorem valid : plan.Valid (code.entry 12) bounds := by
  refine ⟨code.entry_pattern, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box0_checked box1_checked) (CoherenceTree.withAngles_split_of box2_checked box3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box4_checked box5_checked) (CoherenceTree.withAngles_split_of box6_checked box7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8_checked box9_checked) (CoherenceTree.withAngles_split_of box10_checked box11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12_checked box13_checked) (CoherenceTree.withAngles_split_of box14_checked box15_checked)))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box16_checked box17_checked) (CoherenceTree.withAngles_split_of box18_checked box19_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box20_checked box21_checked) (CoherenceTree.withAngles_split_of box22_checked box23_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box24_checked box25_checked) (CoherenceTree.withAngles_split_of box26_checked box27_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box28_checked box29_checked) (CoherenceTree.withAngles_split_of box30_checked box31_checked))))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box32_checked box33_checked) (CoherenceTree.withAngles_split_of box34_checked box35_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box36_checked box37_checked) (CoherenceTree.withAngles_split_of box38_checked box39_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box40_checked box41_checked) (CoherenceTree.withAngles_split_of box42_checked box43_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box44_checked box45_checked) (CoherenceTree.withAngles_split_of box46_checked box47_checked)))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box48_checked box49_checked) (CoherenceTree.withAngles_split_of box50_checked box51_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box52_checked box53_checked) (CoherenceTree.withAngles_split_of box54_checked box55_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box56_checked box57_checked) (CoherenceTree.withAngles_split_of box58_checked box59_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box60_checked box61_checked) (CoherenceTree.withAngles_split_of box62_checked box63_checked))))))

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS}
    (he : Census.PackedDiskBridge.SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30484) : False :=
  motion_impossible_on_packed_leaf s he hm rotation_checked plan bounds
    (by decide +kernel) (by decide +kernel) valid

end LinePackings.Certificates.Direct.TwelveMotion.Row30484
