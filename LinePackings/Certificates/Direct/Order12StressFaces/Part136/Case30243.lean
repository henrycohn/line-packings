module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box15

/-! # Ordered-face row 30243

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30243 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30243_0) (box30243_1)) (.split (204896190859312) (box30243_2) (box30243_3))) (.split (206004498580110) (.split (205635062673177) (box30243_4) (box30243_5)) (.split (206373934487043) (box30243_6) (box30243_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30243_8) (box30243_9)) (.split (207851678114774) (box30243_10) (box30243_11))) (.split (208959985835573) (.split (208590549928640) (box30243_12) (box30243_13)) (.split (209329421742506) (box30243_14) (box30243_15))))

theorem tree30243_checked : tree30243.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30243_0_checked box30243_1_checked) (CoherenceTree.withAngles_split_of box30243_2_checked box30243_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30243_4_checked box30243_5_checked) (CoherenceTree.withAngles_split_of box30243_6_checked box30243_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30243_8_checked box30243_9_checked) (CoherenceTree.withAngles_split_of box30243_10_checked box30243_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30243_12_checked box30243_13_checked) (CoherenceTree.withAngles_split_of box30243_14_checked box30243_15_checked))))

def case30243 : FaceCase 12 Order12.bounds tab12 where
  index := 30243
  code := ⟨"12 bcd,aef,afg,aghi,bjk,bHIc,cld,dKFi,dhFj,eiL,eLH,gJK",12,0xa04000204010100484021001401404045,[0x228404,0x330804,0x48940c06,0xf19a4616,0x1aca14,0x2b4e14,0xa7d1025,0x9ab9635,0x1969c5446,0x17095da56,0xead9865,0x41c63,0xdbd1e75,0x3e273,0xa5e484,0x9daa94,0x45ea3,0x3a0b3]⟩
  orientation := row30243Orientation
  cuts := row30243Cuts
  tree := tree30243
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30243_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
