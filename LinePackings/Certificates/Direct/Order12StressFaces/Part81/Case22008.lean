module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13

/-! # Ordered-face row 22008

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22008 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box22008_0) (box22008_1)) (.split (206004498580110) (.split (205635062673177) (box22008_2) (box22008_3)) (.split (206373934487043) (box22008_4) (box22008_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box22008_6) (box22008_7)) (.split (207851678114774) (box22008_8) (box22008_9))) (.split (208959985835573) (.split (208590549928640) (box22008_10) (box22008_11)) (.split (209329421742506) (box22008_12) (box22008_13))))

theorem tree22008_checked : tree22008.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22008_0_checked box22008_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22008_2_checked box22008_3_checked) (CoherenceTree.withAngles_split_of box22008_4_checked box22008_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22008_6_checked box22008_7_checked) (CoherenceTree.withAngles_split_of box22008_8_checked box22008_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22008_10_checked box22008_11_checked) (CoherenceTree.withAngles_split_of box22008_12_checked box22008_13_checked))))

def case22008 : FaceCase 12 Order12.bounds tab12 where
  index := 22008
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,blc,cJEh,cgi,dhKL,dLG,eIl,fkIJ",12,0x681000804002040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0xab51025,0x79b1235,0x9add635,0xc9d9445,0x39843,0xbbc9a55,0x35e53,0x95e064,0x8da674,0x148bda85,0xc742a95,0x5eb03,0x52d13]⟩
  orientation := row22008Orientation
  cuts := row22008Cuts
  tree := tree22008
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22008_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
