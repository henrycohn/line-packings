module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Box10

/-! # Ordered-face row 30208

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30208 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30208_0) (box30208_1)) (.split (204896190859312) (box30208_2) (box30208_3))) (.split (206004498580110) (.split (205635062673177) (box30208_4) (box30208_5)) (.split (206373934487043) (box30208_6) (box30208_7)))) (.split (208221114021707) (.split (207482242207841) (box30208_8) (box30208_9)) (box30208_10))

theorem tree30208_checked : tree30208.withAngles row30208Pattern row30208Orientation.signs row30208Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30208_0_checked box30208_1_checked) (CoherenceTree.withAngles_split_of box30208_2_checked box30208_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30208_4_checked box30208_5_checked) (CoherenceTree.withAngles_split_of box30208_6_checked box30208_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30208_8_checked box30208_9_checked) box30208_10_checked))

def case30208 : FaceCase 12 Order12.bounds tab12 where
  index := 30208
  code := ⟨"12 bcd,aef,afg,aghi,bijk,bklc,cJd,dJK,dLe,eLGH,eHf,fIJ",12,0x28100021400a100014001001401404045,[0x228404,0x330804,0x2440c05,0x78a4615,0x1aca14,0x2b4e14,0x551024,0x4d5634,0xc9d9445,0xbbc9a55,0x74d864,0x2175d5c66,0x6c9e74,0x1f455a276,0x95e084,0xa3e484,0x8da694,0x9baa94]⟩
  orientation := row30208Orientation
  cuts := row30208Cuts
  tree := tree30208
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30208_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
