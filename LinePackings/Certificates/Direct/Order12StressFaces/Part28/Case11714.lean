module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Box11

/-! # Ordered-face row 11714

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11714 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11714_0) (box11714_1)) (.split (204896190859312) (box11714_2) (box11714_3))) (.split (206004498580110) (.split (205635062673177) (box11714_4) (box11714_5)) (.split (206373934487043) (box11714_6) (box11714_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11714_8) (box11714_9)) (box11714_10)) (box11714_11))

theorem tree11714_checked : tree11714.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11714_0_checked box11714_1_checked) (CoherenceTree.withAngles_split_of box11714_2_checked box11714_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11714_4_checked box11714_5_checked) (CoherenceTree.withAngles_split_of box11714_6_checked box11714_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11714_8_checked box11714_9_checked) box11714_10_checked) box11714_11_checked))

def case11714 : FaceCase 12 Order12.bounds tab12 where
  index := 11714
  code := ⟨"12 bcd,ade,afg,ahib,bjf,cekl,clJh,dgK,dLj,eiGk,fjH,fIg",12,0x85001210012100004041000411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x8940c25,0x78cd235,0x659444,0x5dda54,0x2175d5c66,0x1f455a276,0x552484,0x9d5694,0x7566c4,0x9c6cc4,0x951ed4,0xbc24d4]⟩
  orientation := row11714Orientation
  cuts := row11714Cuts
  tree := tree11714
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11714_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
