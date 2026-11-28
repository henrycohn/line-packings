module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15

/-! # Ordered-face row 22007

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22007 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box22007_0) (box22007_1)) (.split (204896190859312) (box22007_2) (box22007_3))) (.split (206004498580110) (.split (205635062673177) (box22007_4) (box22007_5)) (.split (206373934487043) (box22007_6) (box22007_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box22007_8) (box22007_9)) (.split (207851678114774) (box22007_10) (box22007_11))) (.split (208959985835573) (.split (208590549928640) (box22007_12) (box22007_13)) (.split (209329421742506) (box22007_14) (box22007_15))))

theorem tree22007_checked : tree22007.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22007_0_checked box22007_1_checked) (CoherenceTree.withAngles_split_of box22007_2_checked box22007_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22007_4_checked box22007_5_checked) (CoherenceTree.withAngles_split_of box22007_6_checked box22007_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22007_8_checked box22007_9_checked) (CoherenceTree.withAngles_split_of box22007_10_checked box22007_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22007_12_checked box22007_13_checked) (CoherenceTree.withAngles_split_of box22007_14_checked box22007_15_checked))))

def case22007 : FaceCase 12 Order12.bounds tab12 where
  index := 22007
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,blc,cJEh,cgi,dhK,dLG,eIl,fkJ",12,0x601000804002040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0xab51025,0x79b1235,0x9add635,0xc9d9445,0x39843,0xbbc9a55,0x35e53,0x12bd6065,0x11a5a675,0x148bda85,0xc742a95]⟩
  orientation := row22007Orientation
  cuts := row22007Cuts
  tree := tree22007
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22007_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
