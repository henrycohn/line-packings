module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box15

/-! # Ordered-face row 21932

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21932 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box21932_0) (box21932_1)) (.split (204896190859312) (box21932_2) (box21932_3))) (.split (206004498580110) (.split (205635062673177) (box21932_4) (box21932_5)) (.split (206373934487043) (box21932_6) (box21932_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21932_8) (box21932_9)) (.split (207851678114774) (box21932_10) (box21932_11))) (.split (208959985835573) (.split (208590549928640) (box21932_12) (box21932_13)) (.split (209329421742506) (box21932_14) (box21932_15))))

theorem tree21932_checked : tree21932.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21932_0_checked box21932_1_checked) (CoherenceTree.withAngles_split_of box21932_2_checked box21932_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21932_4_checked box21932_5_checked) (CoherenceTree.withAngles_split_of box21932_6_checked box21932_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21932_8_checked box21932_9_checked) (CoherenceTree.withAngles_split_of box21932_10_checked box21932_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21932_12_checked box21932_13_checked) (CoherenceTree.withAngles_split_of box21932_14_checked box21932_15_checked))))

def case21932 : FaceCase 12 Order12.bounds tab12 where
  index := 21932
  code := ⟨"12 bcd,adef,afgh,aijb,bGHk,blc,cJE,cEi,dhK,dLG,eIl,fkJ",12,0x601000804002040404008408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0xab51025,0x79b1235,0x9add635,0xc9d9445,0x725844,0xbbc9a55,0x6a1e54,0x12bd6065,0x11a5a675,0xa45e84,0x742a94]⟩
  orientation := row21932Orientation
  cuts := row21932Cuts
  tree := tree21932
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21932_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
