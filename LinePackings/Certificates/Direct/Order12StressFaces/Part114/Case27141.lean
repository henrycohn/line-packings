module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15

/-! # Ordered-face row 27141

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27141 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27141_0) (box27141_1)) (.split (204896190859312) (box27141_2) (box27141_3))) (.split (206004498580110) (.split (205635062673177) (box27141_4) (box27141_5)) (.split (206373934487043) (box27141_6) (box27141_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27141_8) (box27141_9)) (.split (207851678114774) (box27141_10) (box27141_11))) (.split (208959985835573) (.split (208590549928640) (box27141_12) (box27141_13)) (.split (209329421742506) (box27141_14) (box27141_15))))

theorem tree27141_checked : tree27141.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27141_0_checked box27141_1_checked) (CoherenceTree.withAngles_split_of box27141_2_checked box27141_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27141_4_checked box27141_5_checked) (CoherenceTree.withAngles_split_of box27141_6_checked box27141_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27141_8_checked box27141_9_checked) (CoherenceTree.withAngles_split_of box27141_10_checked box27141_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27141_12_checked box27141_13_checked) (CoherenceTree.withAngles_split_of box27141_14_checked box27141_15_checked))))

def case27141 : FaceCase 12 Order12.bounds tab12 where
  index := 27141
  code := ⟨"12 bcd,adef,agh,aieb,bdjk,bklg,cfJ,cKi,dhL,eLG,eHf,fIJ",12,0x281000214002100404000410400444145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0x1d54cd846,0x1b2451e56,0x895e065,0x11b4d275,0x168be8a5,0x64eca4,0xbc9ab4,0x15742eb5]⟩
  orientation := row27141Orientation
  cuts := row27141Cuts
  tree := tree27141
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
