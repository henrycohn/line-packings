module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Box12

/-! # Ordered-face row 29527

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree29527 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box29527_0) (.split (206004498580110) (.split (205635062673177) (box29527_1) (box29527_2)) (.split (206373934487043) (box29527_3) (box29527_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box29527_5) (box29527_6)) (.split (207851678114774) (box29527_7) (box29527_8))) (.split (208959985835573) (.split (208590549928640) (box29527_9) (box29527_10)) (.split (209329421742506) (box29527_11) (box29527_12))))

theorem tree29527_checked : tree29527.withAngles row29527Pattern row29527Orientation.signs row29527Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29527_0_checked (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29527_1_checked box29527_2_checked) (CoherenceTree.withAngles_split_of box29527_3_checked box29527_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29527_5_checked box29527_6_checked) (CoherenceTree.withAngles_split_of box29527_7_checked box29527_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29527_9_checked box29527_10_checked) (CoherenceTree.withAngles_split_of box29527_11_checked box29527_12_checked))))

def case29527 : FaceCase 12 Order12.bounds tab12 where
  index := 29527
  code := ⟨"12 bcd,adef,aghi,ajeb,bdHk,bklg,cfh,cgJE,cKL,dLH,eIf,fIJ",12,0x281000814008040001048410400444145,[0x4628405,0xd2bc0806,0x8c03,0x1c613,0x35b4a15,0xb1b4ce16,0x20c23,0x551024,0x1d233,0x4d5634,0x39843,0x10aa5c45,0x35e53,0xf452255,0x43e464,0x9b9274,0xb468a4,0xc74eca5,0x1793dab5,0xac2eb4]⟩
  orientation := row29527Orientation
  cuts := row29527Cuts
  tree := tree29527
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29527_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
