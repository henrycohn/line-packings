module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15

/-! # Ordered-face row 30336

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30336 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30336_0) (box30336_1)) (.split (204896190859312) (box30336_2) (box30336_3))) (.split (206004498580110) (.split (205635062673177) (box30336_4) (box30336_5)) (.split (206373934487043) (box30336_6) (box30336_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30336_8) (box30336_9)) (.split (207851678114774) (box30336_10) (box30336_11))) (.split (208959985835573) (.split (208590549928640) (box30336_12) (box30336_13)) (.split (209329421742506) (box30336_14) (box30336_15))))

theorem tree30336_checked : tree30336.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30336_0_checked box30336_1_checked) (CoherenceTree.withAngles_split_of box30336_2_checked box30336_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30336_4_checked box30336_5_checked) (CoherenceTree.withAngles_split_of box30336_6_checked box30336_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30336_8_checked box30336_9_checked) (CoherenceTree.withAngles_split_of box30336_10_checked box30336_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30336_12_checked box30336_13_checked) (CoherenceTree.withAngles_split_of box30336_14_checked box30336_15_checked))))

def case30336 : FaceCase 12 Order12.bounds tab12 where
  index := 30336
  code := ⟨"12 bcd,aef,afg,ahi,bijk,bklc,cIJ,dJKL,dLGe,eGH,eHf,fHI",12,0xa100021400a100214001000401404045,[0x228404,0xce9b0806,0x2440c05,0x78a4615,0x1aca14,0xad93ce16,0x551024,0x4d5634,0xc8d9445,0xbbc1a55,0x85dc64,0x7da274,0x936084,0xa3e484,0x8b2694,0x9baa94,0xb3e8a4,0xabaeb4]⟩
  orientation := row30336Orientation
  cuts := row30336Cuts
  tree := tree30336
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30336_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
