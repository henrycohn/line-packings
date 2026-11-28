module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Box11

/-! # Ordered-face row 27793

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27793 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27793_0) (box27793_1)) (.split (204896190859312) (box27793_2) (box27793_3))) (.split (206004498580110) (.split (205635062673177) (box27793_4) (box27793_5)) (.split (206373934487043) (box27793_6) (box27793_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27793_8) (box27793_9)) (box27793_10)) (box27793_11))

theorem tree27793_checked : tree27793.withAngles row27793Pattern row27793Orientation.signs row27793Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27793_0_checked box27793_1_checked) (CoherenceTree.withAngles_split_of box27793_2_checked box27793_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27793_4_checked box27793_5_checked) (CoherenceTree.withAngles_split_of box27793_6_checked box27793_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27793_8_checked box27793_9_checked) box27793_10_checked) box27793_11_checked))

def case27793 : FaceCase 12 Order12.bounds tab12 where
  index := 27793
  code := ⟨"12 bcd,adef,agh,aijb,bjHk,bklg,cfJ,cEi,dhKL,dLGe,eIf,fIJ",12,0x281000814002140404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x448c24,0x551024,0x3cd234,0x4d5634,0xe4cd845,0xd921e55,0x95e064,0x8da674,0xa45e84,0x742a94,0xb468a4,0x64eca4,0xbc9ab4,0xac2eb4]⟩
  orientation := row27793Orientation
  cuts := row27793Cuts
  tree := tree27793
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27793_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
