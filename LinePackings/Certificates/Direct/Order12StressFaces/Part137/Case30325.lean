module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Box15

/-! # Ordered-face row 30325

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30325 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30325_0) (box30325_1)) (.split (204896190859312) (box30325_2) (box30325_3))) (.split (206004498580110) (.split (205635062673177) (box30325_4) (box30325_5)) (.split (206373934487043) (box30325_6) (box30325_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30325_8) (box30325_9)) (.split (207851678114774) (box30325_10) (box30325_11))) (.split (208959985835573) (.split (208590549928640) (box30325_12) (box30325_13)) (.split (209329421742506) (box30325_14) (box30325_15))))

theorem tree30325_checked : tree30325.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30325_0_checked box30325_1_checked) (CoherenceTree.withAngles_split_of box30325_2_checked box30325_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30325_4_checked box30325_5_checked) (CoherenceTree.withAngles_split_of box30325_6_checked box30325_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30325_8_checked box30325_9_checked) (CoherenceTree.withAngles_split_of box30325_10_checked box30325_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30325_12_checked box30325_13_checked) (CoherenceTree.withAngles_split_of box30325_14_checked box30325_15_checked))))

def case30325 : FaceCase 12 Order12.bounds tab12 where
  index := 30325
  code := ⟨"12 bcd,aef,afg,ahi,bij,bklc,clIJ,dKL,dLGe,eGk,fjH,fHIg",12,0xa5001210002100214001000401404045,[0x228404,0x19d59b0807,0x2440c05,0x78a4615,0x1aca14,0x15b2a3ce17,0xaa49025,0x99d5635,0x659444,0x5dda54,0x85dc64,0x7da274,0x936084,0x8b2694,0xb3e8a4,0xabaeb4,0x46cc3,0x5e0d3]⟩
  orientation := row30325Orientation
  cuts := row30325Cuts
  tree := tree30325
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30325_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
