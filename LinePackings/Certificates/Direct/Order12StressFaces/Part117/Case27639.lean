module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Box15

/-! # Ordered-face row 27639

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27639 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27639_0) (box27639_1)) (.split (204896190859312) (box27639_2) (box27639_3))) (.split (206004498580110) (.split (205635062673177) (box27639_4) (box27639_5)) (.split (206373934487043) (box27639_6) (box27639_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27639_8) (box27639_9)) (.split (207851678114774) (box27639_10) (box27639_11))) (.split (208959985835573) (.split (208590549928640) (box27639_12) (box27639_13)) (.split (209329421742506) (box27639_14) (box27639_15))))

theorem tree27639_checked : tree27639.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27639_0_checked box27639_1_checked) (CoherenceTree.withAngles_split_of box27639_2_checked box27639_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27639_4_checked box27639_5_checked) (CoherenceTree.withAngles_split_of box27639_6_checked box27639_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27639_8_checked box27639_9_checked) (CoherenceTree.withAngles_split_of box27639_10_checked box27639_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27639_12_checked box27639_13_checked) (CoherenceTree.withAngles_split_of box27639_14_checked box27639_15_checked))))

def case27639 : FaceCase 12 Order12.bounds tab12 where
  index := 27639
  code := ⟨"12 bcd,adef,agh,aijb,bjGk,bkl,clE,cKi,dhL,dLe,eHf,fIJg",12,0x285000214000140404000408400404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x448c24,0x551024,0x3cd234,0x4d5634,0xeaa5845,0xd451e55,0x95e064,0x8da674,0x6de484,0x9d9894,0x168be8a5,0x15742eb5]⟩
  orientation := row27639Orientation
  cuts := row27639Cuts
  tree := tree27639
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27639_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
