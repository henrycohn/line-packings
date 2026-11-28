module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15

/-! # Ordered-face row 12898

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12898 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12898_0) (box12898_1)) (.split (204896190859312) (box12898_2) (box12898_3))) (.split (206004498580110) (.split (205635062673177) (box12898_4) (box12898_5)) (.split (206373934487043) (box12898_6) (box12898_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12898_8) (box12898_9)) (.split (207851678114774) (box12898_10) (box12898_11))) (.split (208959985835573) (.split (208590549928640) (box12898_12) (box12898_13)) (.split (209329421742506) (box12898_14) (box12898_15))))

theorem tree12898_checked : tree12898.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12898_0_checked box12898_1_checked) (CoherenceTree.withAngles_split_of box12898_2_checked box12898_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12898_4_checked box12898_5_checked) (CoherenceTree.withAngles_split_of box12898_6_checked box12898_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12898_8_checked box12898_9_checked) (CoherenceTree.withAngles_split_of box12898_10_checked box12898_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12898_12_checked box12898_13_checked) (CoherenceTree.withAngles_split_of box12898_14_checked box12898_15_checked))))

def case12898 : FaceCase 12 Order12.bounds tab12 where
  index := 12898
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,cel,cIJK,dKL,dLGj,eiG,eGH,fHI",12,0xa1000284012100204001000411004145,[0x4520405,0xceab0806,0x8c03,0x1c613,0x34aca15,0xada3ce16,0x8940c25,0x78cd235,0xc8d9445,0xbbc1a55,0x85dc64,0x7da274,0xa36484,0xab3e885,0x1575d695,0x9b2a94,0x4e2c3,0x424d3]⟩
  orientation := row12898Orientation
  cuts := row12898Cuts
  tree := tree12898
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12898_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
