module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Box12

/-! # Ordered-face row 12902

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12902 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box12902_0) (box12902_1)) (.split (206004498580110) (box12902_2) (.split (206373934487043) (box12902_3) (box12902_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12902_5) (box12902_6)) (.split (207851678114774) (box12902_7) (box12902_8))) (.split (208959985835573) (.split (208590549928640) (box12902_9) (box12902_10)) (.split (209329421742506) (box12902_11) (box12902_12))))

theorem tree12902_checked : tree12902.withAngles row12902Pattern row12902Orientation.signs row12902Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12902_0_checked box12902_1_checked) (CoherenceTree.withAngles_split_of box12902_2_checked (CoherenceTree.withAngles_split_of box12902_3_checked box12902_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12902_5_checked box12902_6_checked) (CoherenceTree.withAngles_split_of box12902_7_checked box12902_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12902_9_checked box12902_10_checked) (CoherenceTree.withAngles_split_of box12902_11_checked box12902_12_checked))))

def case12902 : FaceCase 12 Order12.bounds tab12 where
  index := 12902
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,cel,cIK,dKL,dLGj,eik,ejGH,fHI",12,0xa1001284010100204001000411004145,[0x4520405,0xceab0806,0x8c03,0x1c613,0x34aca15,0xada3ce16,0x8940c25,0x78cd235,0xc8d9445,0xbbc1a55,0x85dc64,0x7da274,0x52483,0xab3e885,0x1575d695,0x4ea93,0xace2c4,0x84a8d4]⟩
  orientation := row12902Orientation
  cuts := row12902Cuts
  tree := tree12902
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12902_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
