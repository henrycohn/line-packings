module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12

/-! # Ordered-face row 21980

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21980 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box21980_0) (.split (206004498580110) (.split (205635062673177) (box21980_1) (box21980_2)) (.split (206373934487043) (box21980_3) (box21980_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21980_5) (box21980_6)) (.split (207851678114774) (box21980_7) (box21980_8))) (.split (208959985835573) (.split (208590549928640) (box21980_9) (box21980_10)) (.split (209329421742506) (box21980_11) (box21980_12))))

theorem tree21980_checked : tree21980.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21980_0_checked (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21980_1_checked box21980_2_checked) (CoherenceTree.withAngles_split_of box21980_3_checked box21980_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21980_5_checked box21980_6_checked) (CoherenceTree.withAngles_split_of box21980_7_checked box21980_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21980_9_checked box21980_10_checked) (CoherenceTree.withAngles_split_of box21980_11_checked box21980_12_checked))))

def case21980 : FaceCase 12 Order12.bounds tab12 where
  index := 21980
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,bklc,cJEh,cgi,dhK,dLG,eIlf,fkJ",12,0x601000814002040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0x551024,0x79b1235,0x4d5634,0xc9d9445,0x39843,0xbbc9a55,0x35e53,0x12bd6065,0x11a5a675,0x148bda85,0xc742a95,0x5a8a3,0x56eb3]⟩
  orientation := row21980Orientation
  cuts := row21980Cuts
  tree := tree21980
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21980_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
