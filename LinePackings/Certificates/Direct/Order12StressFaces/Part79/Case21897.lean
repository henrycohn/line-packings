module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Box15

/-! # Ordered-face row 21897

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21897 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box21897_0) (box21897_1)) (.split (204896190859312) (box21897_2) (box21897_3))) (.split (206004498580110) (.split (205635062673177) (box21897_4) (box21897_5)) (.split (206373934487043) (box21897_6) (box21897_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21897_8) (box21897_9)) (.split (207851678114774) (box21897_10) (box21897_11))) (.split (208959985835573) (.split (208590549928640) (box21897_12) (box21897_13)) (.split (209329421742506) (box21897_14) (box21897_15))))

theorem tree21897_checked : tree21897.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21897_0_checked box21897_1_checked) (CoherenceTree.withAngles_split_of box21897_2_checked box21897_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21897_4_checked box21897_5_checked) (CoherenceTree.withAngles_split_of box21897_6_checked box21897_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21897_8_checked box21897_9_checked) (CoherenceTree.withAngles_split_of box21897_10_checked box21897_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21897_12_checked box21897_13_checked) (CoherenceTree.withAngles_split_of box21897_14_checked box21897_15_checked))))

def case21897 : FaceCase 12 Order12.bounds tab12 where
  index := 21897
  code := ⟨"12 bcd,adef,afgh,aijb,bGHk,bklc,cJE,cEi,dhK,dLG,eIlf,fkJ",12,0x601000814002040404008408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0x551024,0x79b1235,0x4d5634,0xc9d9445,0x725844,0xbbc9a55,0x6a1e54,0x12bd6065,0x11a5a675,0xa45e84,0x742a94,0x5a8a3,0x56eb3]⟩
  orientation := row21897Orientation
  cuts := row21897Cuts
  tree := tree21897
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21897_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
