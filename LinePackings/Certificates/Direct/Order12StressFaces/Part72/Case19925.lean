module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Box08

/-! # Ordered-face row 19925

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree19925 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box19925_0) (box19925_1)) (.split (208221114021707) (.split (207482242207841) (box19925_2) (.split (207851678114774) (box19925_3) (box19925_4))) (.split (208959985835573) (.split (208590549928640) (box19925_5) (box19925_6)) (.split (209329421742506) (box19925_7) (box19925_8))))

theorem tree19925_checked : tree19925.withAngles row19925Pattern row19925Orientation.signs row19925Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19925_0_checked box19925_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19925_2_checked (CoherenceTree.withAngles_split_of box19925_3_checked box19925_4_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19925_5_checked box19925_6_checked) (CoherenceTree.withAngles_split_of box19925_7_checked box19925_8_checked))))

def case19925 : FaceCase 12 Order12.bounds tab12 where
  index := 19925
  code := ⟨"12 bcd,adef,afg,ahib,bjk,blc,cJK,dKLi,dhLj,eiG,eGHl,fkHI",12,0x4a1000284012100404001000401404145,[0x228404,0xceab0806,0x8c03,0x1c613,0x1aca14,0xada3ce16,0x8940c25,0xab51025,0x78cd235,0x9add635,0x1938d9446,0x177849a56,0x41c63,0x3e273,0xa36484,0x9b2a94,0x5eae3,0x42ee3,0x5a2f3,0x52cf3]⟩
  orientation := row19925Orientation
  cuts := row19925Cuts
  tree := tree19925
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree19925_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
