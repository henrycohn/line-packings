module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Box11

/-! # Ordered-face row 22002

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22002 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box22002_0) (.split (206004498580110) (box22002_1) (.split (206373934487043) (box22002_2) (box22002_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box22002_4) (box22002_5)) (.split (207851678114774) (box22002_6) (box22002_7))) (.split (208959985835573) (.split (208590549928640) (box22002_8) (box22002_9)) (.split (209329421742506) (box22002_10) (box22002_11))))

theorem tree22002_checked : tree22002.withAngles row22002Pattern row22002Orientation.signs row22002Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22002_0_checked (CoherenceTree.withAngles_split_of box22002_1_checked (CoherenceTree.withAngles_split_of box22002_2_checked box22002_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22002_4_checked box22002_5_checked) (CoherenceTree.withAngles_split_of box22002_6_checked box22002_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22002_8_checked box22002_9_checked) (CoherenceTree.withAngles_split_of box22002_10_checked box22002_11_checked))))

def case22002 : FaceCase 12 Order12.bounds tab12 where
  index := 22002
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,blc,cJEh,cgK,dKL,dLG,eHIl,fkIJ",12,0x681000a04002040004040408401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x86c8c25,0xab51025,0x79b1235,0x9add635,0xc9d9445,0x39843,0xbbc9a55,0x35e53,0x95e064,0x8da674,0xa3da84,0x63aa94,0x5eb03,0x52d13]⟩
  orientation := row22002Orientation
  cuts := row22002Cuts
  tree := tree22002
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22002_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
